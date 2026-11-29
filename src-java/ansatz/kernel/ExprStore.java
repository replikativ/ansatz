// Ansatz kernel — File-backed expression store for large imports.

package ansatz.kernel;

import java.io.*;
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

/**
 * File-backed expression store that keeps expressions on disk and deserializes on demand.
 *
 * <p>Replaces ArrayList&lt;Expr&gt; in the parser to avoid holding all Expr objects on the
 * JVM heap simultaneously. For Mathlib (~91M expressions, ~7GB on heap), this reduces
 * heap usage to ~1.2GB by keeping expression data in a temp file backed by OS page cache.
 *
 * <p>Two-phase caching:
 * <ul>
 *   <li><b>Parse phase</b>: Direct-mapped ring buffer (256K slots). During bottom-up
 *       construction, recently stored IDs are the ones most likely to be resolved next.
 *   <li><b>TC phase</b>: Larger direct-mapped hash cache (1M slots) with SoftReferences
 *       for GC-friendly random access patterns during type checking.
 * </ul>
 *
 * <p>Binary format per expression tag (compact, average ~10 bytes):
 * <ul>
 *   <li>BVAR: tag(1) + index(8) = 9 bytes
 *   <li>SORT: tag(1) + level-id(4) = 5 bytes
 *   <li>CONST: tag(1) + name-id(4) + num-levels(2) + level-ids(4*n) = 7+4n bytes
 *   <li>APP: tag(1) + fn-id(4) + arg-id(4) = 9 bytes
 *   <li>LAM/FORALL: tag(1) + binder-info(1) + name-id(4) + type-id(4) + body-id(4) = 14 bytes
 *   <li>LET: tag(1) + name-id(4) + type-id(4) + value-id(4) + body-id(4) = 17 bytes
 *   <li>LIT_NAT: tag(1) + byte-length(2) + bigint-bytes(n) = 3+n bytes
 *   <li>LIT_STR: tag(1) + str-length(4) + utf8-bytes(n) = 5+n bytes
 *   <li>MDATA: tag(1) + expr-id(4) = 5 bytes
 *   <li>PROJ: tag(1) + name-id(4) + index(4) + expr-id(4) = 13 bytes
 *   <li>FVAR: tag(1) + id(8) = 9 bytes
 * </ul>
 *
 * <p>Store format 3 writes wide and complete records instead of four of the above (the old tags
 * stay readable, so a format 1/2 store's records decode as before):
 * <ul>
 *   <li>CONST_W (12): tag(1) + name-id(4) + num-levels(4) + level-ids(4*n)
 *   <li>LIT_NAT_W (13): tag(1) + byte-length(4) + bigint-bytes(n)
 *   <li>LET_W (14): tag(1) + name-id(4) + type-id(4) + value-id(4) + body-id(4) + nondep(1)
 *   <li>MDATA_W (15): tag(1) + expr-id(4) + entries(4) + per entry key-len(4) key-utf8
 *       value-len(4) value-utf8 — the KVMap in order, each value as lean4export renders it
 * </ul>
 */
public final class ExprStore implements Closeable {

    // --- Binary format tags ---
    private static final byte TAG_BVAR = 0;
    private static final byte TAG_SORT = 1;
    private static final byte TAG_CONST = 2;
    private static final byte TAG_APP = 3;
    private static final byte TAG_LAM = 4;
    private static final byte TAG_FORALL = 5;
    private static final byte TAG_LET = 6;
    private static final byte TAG_LIT_NAT = 7;
    private static final byte TAG_LIT_STR = 8;
    private static final byte TAG_MDATA = 9;
    private static final byte TAG_PROJ = 10;
    private static final byte TAG_FVAR = 11;
    private static final byte TAG_CONST_W = 12;
    private static final byte TAG_LIT_NAT_W = 13;
    private static final byte TAG_LET_W = 14;
    private static final byte TAG_MDATA_W = 15;

    // --- Binder info encoding ---
    private static final byte BI_DEFAULT = 0;
    private static final byte BI_IMPLICIT = 1;
    private static final byte BI_STRICT_IMPLICIT = 2;
    private static final byte BI_INST_IMPLICIT = 3;

    /** Binder info lookup table: byte → Clojure keyword. */
    private static final Object[] BINDER_INFOS;
    static {
        BINDER_INFOS = new Object[4];
        BINDER_INFOS[BI_DEFAULT] = clojure.lang.Keyword.intern(null, "default");
        BINDER_INFOS[BI_IMPLICIT] = clojure.lang.Keyword.intern(null, "implicit");
        BINDER_INFOS[BI_STRICT_IMPLICIT] = clojure.lang.Keyword.intern(null, "strict-implicit");
        BINDER_INFOS[BI_INST_IMPLICIT] = clojure.lang.Keyword.intern(null, "inst-implicit");
    }

    // --- Offset index (two-level paged array) ---
    private static final int PAGE_BITS = 12;
    private static final int PAGE_SIZE = 1 << PAGE_BITS; // 4096
    private static final int PAGE_MASK = PAGE_SIZE - 1;
    private static final long UNSET_OFFSET = -1L;

    private long[][] offsets; // offsets[id >> PAGE_BITS][id & PAGE_MASK]
    private int numPages;

    // --- Parse-phase ring buffer (direct-mapped cache) ---
    private static final int RING_BITS = 18;
    private static final int RING_SIZE = 1 << RING_BITS; // 262144 (256K)
    private static final int RING_MASK = RING_SIZE - 1;

    private final Expr[] ringBuf = new Expr[RING_SIZE];
    private final int[] ringIds = new int[RING_SIZE];

    // --- TC-phase hash cache (direct-mapped with SoftReferences) ---
    private static final int CACHE_BITS = 20;
    private static final int CACHE_SIZE = 1 << CACHE_BITS; // 1048576 (1M)
    private static final int CACHE_MASK = CACHE_SIZE - 1;

    private int[] cacheIds;
    @SuppressWarnings("unchecked")
    private java.lang.ref.SoftReference<Expr>[] cacheRefs;

    // --- File I/O ---
    private final File tempFile;
    private DataOutputStream writer;
    private RandomAccessFile reader;
    private long writePos;
    private boolean writerDirty;

    // --- Dependencies ---
    private final ArrayList<?> names;  // index → Name
    private final ArrayList<?> levels; // index → Level

    // --- State ---
    private int maxId; // 1 + highest stored ID
    private boolean parsePhase = true;

    /**
     * Create a new file-backed expression store.
     *
     * @param names  the name table (ArrayList of Name objects, indexed by name ID)
     * @param levels the level table (ArrayList of Level objects, indexed by level ID)
     */
    public ExprStore(ArrayList<?> names, ArrayList<?> levels) throws IOException {
        this.names = names;
        this.levels = levels;

        // Initialize offset index
        this.numPages = 64; // start with 64 pages = 256K slots
        this.offsets = new long[numPages][];

        // Initialize ring buffer IDs to -1 (no entry)
        Arrays.fill(ringIds, -1);

        // Open temp file
        this.tempFile = File.createTempFile("ansatz-expr-store-", ".bin");
        this.tempFile.deleteOnExit();
        FileOutputStream fos = new FileOutputStream(tempFile);
        this.writer = new DataOutputStream(new BufferedOutputStream(fos, 65536));
        this.reader = new RandomAccessFile(tempFile, "r");
        this.writePos = 0;
        this.writerDirty = false;
        this.maxId = 0;
    }

    // --- Offset index management ---

    private void ensureOffsetSlot(int id) {
        int pageIdx = id >> PAGE_BITS;
        if (pageIdx >= numPages) {
            int newNumPages = Math.max(numPages * 2, pageIdx + 1);
            long[][] newOffsets = new long[newNumPages][];
            System.arraycopy(offsets, 0, newOffsets, 0, numPages);
            offsets = newOffsets;
            numPages = newNumPages;
        }
        if (offsets[pageIdx] == null) {
            offsets[pageIdx] = new long[PAGE_SIZE];
            Arrays.fill(offsets[pageIdx], UNSET_OFFSET);
        }
    }

    private long getOffset(int id) {
        int pageIdx = id >> PAGE_BITS;
        if (pageIdx >= numPages || offsets[pageIdx] == null) {
            return UNSET_OFFSET;
        }
        return offsets[pageIdx][id & PAGE_MASK];
    }

    private void setOffset(int id, long offset) {
        ensureOffsetSlot(id);
        offsets[id >> PAGE_BITS][id & PAGE_MASK] = offset;
        if (id >= maxId) maxId = id + 1;
    }

    // --- Flush writer before reads ---

    private void flushIfNeeded() throws IOException {
        if (writerDirty) {
            writer.flush();
            writerDirty = false;
        }
    }

    // --- Store methods (called by parser with raw integer IDs from JSON) ---

    public void storeBvar(int id, long idx) throws IOException {
        setOffset(id, writePos);
        writer.writeByte(TAG_BVAR);
        writer.writeLong(idx);
        writePos += 9;
        writerDirty = true;
    }

    public void storeSort(int id, int levelId) throws IOException {
        setOffset(id, writePos);
        writer.writeByte(TAG_SORT);
        writer.writeInt(levelId);
        writePos += 5;
        writerDirty = true;
    }

    public void storeConst(int id, int nameId, int[] levelIds) throws IOException {
        setOffset(id, writePos);
        checkedLen(8L + 4L * levelIds.length);
        writer.writeByte(TAG_CONST_W);
        writer.writeInt(nameId);
        writer.writeInt(levelIds.length);
        for (int lid : levelIds) {
            writer.writeInt(lid);
        }
        writePos += 9 + 4L * levelIds.length;
        writerDirty = true;
    }

    public void storeApp(int id, int fnId, int argId) throws IOException {
        setOffset(id, writePos);
        writer.writeByte(TAG_APP);
        writer.writeInt(fnId);
        writer.writeInt(argId);
        writePos += 9;
        writerDirty = true;
    }

    public void storeLam(int id, byte binderInfo, int nameId, int typeId, int bodyId) throws IOException {
        setOffset(id, writePos);
        writer.writeByte(TAG_LAM);
        writer.writeByte(binderInfo);
        writer.writeInt(nameId);
        writer.writeInt(typeId);
        writer.writeInt(bodyId);
        writePos += 14;
        writerDirty = true;
    }

    public void storeForall(int id, byte binderInfo, int nameId, int typeId, int bodyId) throws IOException {
        setOffset(id, writePos);
        writer.writeByte(TAG_FORALL);
        writer.writeByte(binderInfo);
        writer.writeInt(nameId);
        writer.writeInt(typeId);
        writer.writeInt(bodyId);
        writePos += 14;
        writerDirty = true;
    }

    public void storeLet(int id, int nameId, int typeId, int valueId, int bodyId) throws IOException {
        storeLet(id, nameId, typeId, valueId, bodyId, false);
    }

    public void storeLet(int id, int nameId, int typeId, int valueId, int bodyId, boolean nondep) throws IOException {
        setOffset(id, writePos);
        writer.writeByte(TAG_LET_W);
        writer.writeInt(nameId);
        writer.writeInt(typeId);
        writer.writeInt(valueId);
        writer.writeInt(bodyId);
        writer.writeByte(nondep ? 1 : 0);
        writePos += 18;
        writerDirty = true;
    }

    public void storeLitNat(int id, BigInteger n) throws IOException {
        // Refuse at import time what Expr.litNat would refuse at read time (a Nat literal is
        // a natural number), so a bad export fails at the offending record, not on first use.
        if (n.signum() < 0)
            throw new IllegalArgumentException(
                "a Nat literal must be non-negative (Lean's Literal.natVal : Nat), got " + n);
        setOffset(id, writePos);
        byte[] bytes = n.toByteArray();
        checkedLen(4L + bytes.length);
        writer.writeByte(TAG_LIT_NAT_W);
        writer.writeInt(bytes.length);
        writer.write(bytes);
        writePos += 5L + bytes.length;
        writerDirty = true;
    }

    public void storeLitStr(int id, String s) throws IOException {
        setOffset(id, writePos);
        byte[] bytes = s.getBytes(StandardCharsets.UTF_8);
        checkedLen(4L + bytes.length);
        writer.writeByte(TAG_LIT_STR);
        writer.writeInt(bytes.length);
        writer.write(bytes);
        writePos += 5L + bytes.length;
        writerDirty = true;
    }

    public void storeMdata(int id, int innerExprId) throws IOException {
        storeMdata(id, innerExprId, new String[0]);
    }

    /** mdata with its KVMap: `kv` alternates keys and rendered values, in order. */
    public void storeMdata(int id, int innerExprId, String[] kv) throws IOException {
        if (kv.length % 2 != 0) throw new IllegalArgumentException("mdata entries come in key/value pairs");
        setOffset(id, writePos);
        writer.writeByte(TAG_MDATA_W);
        writer.writeInt(innerExprId);
        byte[][] parts = new byte[kv.length][];
        long n = 9;
        for (int i = 0; i < kv.length; i++) {
            parts[i] = kv[i].getBytes(StandardCharsets.UTF_8);
            n += 4L + parts[i].length;
        }
        checkedLen(n - 1);   // a record readRaw could not return is refused when it is written
        writer.writeInt(kv.length / 2);
        for (byte[] b : parts) {
            writer.writeInt(b.length);
            writer.write(b);
        }
        writePos += n;
        writerDirty = true;
    }

    /** The KVMap of a decoded mdata record as an immutable vector of [key value] string pairs
     *  (null for a format 1/2 record, which kept none). */
    public static Object mdataPayload(String[] kv) {
        java.util.ArrayList<Object> pairs = new java.util.ArrayList<>(kv.length / 2);
        for (int i = 0; i < kv.length; i += 2)
            pairs.add(clojure.lang.PersistentVector.create(kv[i], kv[i + 1]));
        return clojure.lang.PersistentVector.create(pairs);
    }

    // --- Record validation shared by every decoder of format-3 records (this file's
    //     resolve, the store's decoder, the bounded evidence reader) ---

    /** A let's nondep flag: exactly 0 or 1. */
    public static boolean nondepFlag(byte b) {
        if (b == 0) return false;
        if (b == 1) return true;
        throw new IllegalArgumentException("Invalid let nondep flag: " + b);
    }

    /** A record count whose items take at least `minBytesEach` bytes: non-negative and backed by
     *  the bytes that remain — checked before anything is allocated from it. */
    public static int checkedCount(int n, java.nio.ByteBuffer bb, int minBytesEach) {
        if (n < 0 || (long) n * minBytesEach > bb.remaining())
            throw new IllegalArgumentException("Invalid record count: " + n);
        return n;
    }

    private static String strictUtf8(byte[] b) {
        try {
            return StandardCharsets.UTF_8.newDecoder()
                .onMalformedInput(java.nio.charset.CodingErrorAction.REPORT)
                .onUnmappableCharacter(java.nio.charset.CodingErrorAction.REPORT)
                .decode(java.nio.ByteBuffer.wrap(b)).toString();
        } catch (java.nio.charset.CharacterCodingException e) {
            throw new IllegalArgumentException("Invalid UTF-8 in a record");
        }
    }

    /** A string field: a checked 32-bit byte length, then strict UTF-8 (string literals and
     *  mdata keys and values). */
    public static String readUtf8(java.nio.ByteBuffer bb) {
        int len = checkedCount(bb.getInt(), bb, 1);
        byte[] b = new byte[len];
        bb.get(b);
        return strictUtf8(b);
    }

    /** The KVMap of an MDATA_W record, read from `bb` after its expression id: a checked entry
     *  count, then checked-length strict UTF-8 keys and values. */
    public static Object readMdataPayload(java.nio.ByteBuffer bb) {
        int entries = checkedCount(bb.getInt(), bb, 8);
        String[] kv = new String[2 * entries];
        for (int i = 0; i < kv.length; i++) kv[i] = readUtf8(bb);
        return mdataPayload(kv);
    }

    public void storeProj(int id, int nameId, int projIdx, int structId) throws IOException {
        if (projIdx < 0)
            throw new IllegalArgumentException("a projection index must be non-negative, got " + projIdx);
        setOffset(id, writePos);
        writer.writeByte(TAG_PROJ);
        writer.writeInt(nameId);
        writer.writeInt(projIdx);
        writer.writeInt(structId);
        writePos += 13;
        writerDirty = true;
    }

    public void storeFvar(int id, long fvarId) throws IOException {
        setOffset(id, writePos);
        writer.writeByte(TAG_FVAR);
        writer.writeLong(fvarId);
        writePos += 9;
        writerDirty = true;
    }

    // --- Resolve method ---

    /**
     * Resolve an expression by ID, returning a full in-memory Expr.
     * Checks cache first (ring buffer in parse phase, hash cache in TC phase),
     * then deserializes from the backing file on miss.
     */
    public Expr resolve(int id) throws IOException {
        // Check cache
        Expr cached = cacheGet(id);
        if (cached != null) return cached;

        // Deserialize from file
        long offset = getOffset(id);
        if (offset == UNSET_OFFSET) {
            throw new IllegalArgumentException("Unknown expr id: " + id);
        }

        flushIfNeeded();
        reader.seek(offset);
        byte tag = reader.readByte();

        Expr result;
        switch (tag) {
            case TAG_BVAR: {
                long idx = reader.readLong();
                result = Expr.bvar(idx);
                break;
            }
            case TAG_SORT: {
                int levelId = reader.readInt();
                Level level = (Level) levels.get(levelId);
                result = Expr.sort(level, Level.hasParam(level));
                break;
            }
            case TAG_CONST:
            case TAG_CONST_W: {
                int nameId = reader.readInt();
                int numLevels = tag == TAG_CONST ? reader.readUnsignedShort() : reader.readInt();
                if (numLevels < 0) throw new IOException("negative universe argument count at offset " + offset);
                Object name = names.get(nameId);
                boolean hasParam = false;
                if (numLevels == 0) {
                    result = Expr.mkConst(name, java.util.Collections.emptyList(), false);
                } else {
                    Object[] lvls = new Object[numLevels];
                    for (int i = 0; i < numLevels; i++) {
                        Level l = (Level) levels.get(reader.readInt());
                        lvls[i] = l;
                        if (!hasParam && Level.hasParam(l)) hasParam = true;
                    }
                    result = Expr.mkConstOwned(name, lvls);
                }
                break;
            }
            case TAG_APP: {
                int fnId = reader.readInt();
                int argId = reader.readInt();
                Expr fn = resolve(fnId);
                Expr arg = resolve(argId);
                result = Expr.app(fn, arg);
                break;
            }
            case TAG_LAM: {
                byte bi = reader.readByte();
                int nameId = reader.readInt();
                int typeId = reader.readInt();
                int bodyId = reader.readInt();
                Object name = names.get(nameId);
                Expr type = resolve(typeId);
                Expr body = resolve(bodyId);
                result = Expr.lam(name, type, body, BINDER_INFOS[bi]);
                break;
            }
            case TAG_FORALL: {
                byte bi = reader.readByte();
                int nameId = reader.readInt();
                int typeId = reader.readInt();
                int bodyId = reader.readInt();
                Object name = names.get(nameId);
                Expr type = resolve(typeId);
                Expr body = resolve(bodyId);
                result = Expr.forall(name, type, body, BINDER_INFOS[bi]);
                break;
            }
            case TAG_LET:
            case TAG_LET_W: {
                int nameId = reader.readInt();
                int typeId = reader.readInt();
                int valueId = reader.readInt();
                int bodyId = reader.readInt();
                boolean nondep = tag == TAG_LET_W && nondepFlag(reader.readByte());
                Object name = names.get(nameId);
                Expr type = resolve(typeId);
                Expr value = resolve(valueId);
                Expr body = resolve(bodyId);
                result = Expr.mkLet(name, type, value, body, nondep);
                break;
            }
            case TAG_LIT_NAT:
            case TAG_LIT_NAT_W: {
                int len = tag == TAG_LIT_NAT ? reader.readUnsignedShort() : reader.readInt();
                if (len < 0) throw new IOException("negative literal length at offset " + offset);
                byte[] bytes = new byte[len];
                reader.readFully(bytes);
                result = Expr.litNat(new BigInteger(bytes));
                break;
            }
            case TAG_LIT_STR: {
                java.nio.ByteBuffer bb = java.nio.ByteBuffer.wrap(readRaw(id));
                bb.get();                                   // tag
                result = Expr.litStr(readUtf8(bb));
                break;
            }
            case TAG_MDATA: {
                int innerExprId = reader.readInt();
                Expr inner = resolve(innerExprId);
                // format 1/2: the KVMap was not kept
                result = Expr.mdata(null, inner);
                break;
            }
            case TAG_MDATA_W: {
                java.nio.ByteBuffer bb = java.nio.ByteBuffer.wrap(readRaw(id));
                bb.get();                                   // tag
                int innerExprId = bb.getInt();
                Object payload = readMdataPayload(bb);
                Expr inner = resolve(innerExprId);
                result = Expr.mdata(payload, inner);
                break;
            }
            case TAG_PROJ: {
                int nameId = reader.readInt();
                int projIdx = reader.readInt();
                int structId = reader.readInt();
                Object name = names.get(nameId);
                Expr struct = resolve(structId);
                result = Expr.proj(name, (long) projIdx, struct);
                break;
            }
            case TAG_FVAR: {
                long fvarId = reader.readLong();
                result = Expr.fvar(fvarId);
                break;
            }
            default:
                throw new IOException("Unknown expr tag: " + tag + " at offset " + offset);
        }

        // Record the source-local address for diagnostics, never equality.
        result.storeId = id;

        // Cache the resolved expression
        cachePut(id, result);
        return result;
    }

    // --- Cache operations ---

    private Expr cacheGet(int id) {
        if (parsePhase) {
            int slot = id & RING_MASK;
            if (ringIds[slot] == id) return ringBuf[slot];
            return null;
        } else {
            int slot = id & CACHE_MASK;
            if (cacheIds[slot] == id) {
                java.lang.ref.SoftReference<Expr> ref = cacheRefs[slot];
                if (ref != null) return ref.get();
            }
            return null;
        }
    }

    private void cachePut(int id, Expr expr) {
        if (parsePhase) {
            int slot = id & RING_MASK;
            ringIds[slot] = id;
            ringBuf[slot] = expr;
        } else {
            int slot = id & CACHE_MASK;
            cacheIds[slot] = id;
            cacheRefs[slot] = new java.lang.ref.SoftReference<>(expr);
        }
    }

    // --- Phase transition ---

    /**
     * Switch from parse phase (ring buffer cache) to TC phase (hash cache).
     * Call this after all expressions have been stored and before type checking begins.
     */
    @SuppressWarnings("unchecked")
    public void finishParsing() throws IOException {
        flushIfNeeded();
        // Release ring buffer
        Arrays.fill(ringBuf, null);
        Arrays.fill(ringIds, -1);
        // Initialize TC-phase hash cache
        cacheIds = new int[CACHE_SIZE];
        cacheRefs = new java.lang.ref.SoftReference[CACHE_SIZE];
        Arrays.fill(cacheIds, -1);
        parsePhase = false;
    }

    // --- Query ---

    /** Whether an expression was stored under `id`. */
    public boolean has(int id) {
        return id >= 0 && id < maxId && getOffset(id) != UNSET_OFFSET;
    }

    /** Number of stored expressions (1 + highest stored ID). */
    public int size() {
        return maxId;
    }

    /** Highest stored ID + 1 (alias for size, for iteration). */
    public int maxId() {
        return maxId;
    }

    /**
     * Read raw binary record for an expression without deserializing into Expr.
     * Returns the complete binary record (tag byte + payload) as a byte array.
     * Useful for bulk export to persistent storage without incurring deserialization cost.
     *
     * @param id the expression ID
     * @return raw bytes for this expression record
     * @throws IOException on I/O error
     * @throws IllegalArgumentException if ID is unknown
     */
    public byte[] readRaw(int id) throws IOException {
        long offset = getOffset(id);
        if (offset == UNSET_OFFSET) {
            throw new IllegalArgumentException("Unknown expr id: " + id);
        }

        flushIfNeeded();
        reader.seek(offset);
        byte tag = reader.readByte();

        int payloadLen;
        switch (tag) {
            case TAG_BVAR:    payloadLen = 8; break;   // long idx
            case TAG_SORT:    payloadLen = 4; break;   // int levelId
            case TAG_CONST: {
                // name(4) + numLevels(2) + levelIds(4*n)
                reader.seek(offset + 1 + 4); // skip tag + nameId
                int numLevels = reader.readUnsignedShort();
                payloadLen = 4 + 2 + 4 * numLevels;
                break;
            }
            case TAG_APP:     payloadLen = 8; break;   // fnId(4) + argId(4)
            case TAG_LAM:     payloadLen = 13; break;  // bi(1) + nameId(4) + typeId(4) + bodyId(4)
            case TAG_FORALL:  payloadLen = 13; break;  // bi(1) + nameId(4) + typeId(4) + bodyId(4)
            case TAG_LET:     payloadLen = 16; break;  // nameId(4) + typeId(4) + valueId(4) + bodyId(4)
            case TAG_LET_W:   payloadLen = 17; break;  // as LET + nondep(1)
            case TAG_CONST_W: {
                reader.seek(offset + 1 + 4);
                long numLevels = reader.readInt() & 0xFFFFFFFFL;
                payloadLen = checkedLen(4 + 4 + 4 * numLevels);
                break;
            }
            case TAG_LIT_NAT_W: {
                reader.seek(offset + 1);
                payloadLen = checkedLen(4 + (reader.readInt() & 0xFFFFFFFFL));
                break;
            }
            case TAG_MDATA_W: {
                reader.seek(offset + 1 + 4);
                int entries = reader.readInt();
                long len = 8;
                for (int i = 0; i < 2 * entries; i++) {
                    long l = reader.readInt() & 0xFFFFFFFFL;
                    reader.seek(reader.getFilePointer() + l);
                    len += 4 + l;
                }
                payloadLen = checkedLen(len);
                break;
            }
            case TAG_LIT_NAT: {
                reader.seek(offset + 1); // skip tag
                int len = reader.readUnsignedShort();
                payloadLen = 2 + len;
                break;
            }
            case TAG_LIT_STR: {
                reader.seek(offset + 1); // skip tag
                int len = reader.readInt();
                payloadLen = 4 + len;
                break;
            }
            case TAG_MDATA:   payloadLen = 4; break;   // innerExprId(4)
            case TAG_PROJ:    payloadLen = 12; break;  // nameId(4) + projIdx(4) + structId(4)
            case TAG_FVAR:    payloadLen = 8; break;   // long fvarId
            default:
                throw new IOException("Unknown expr tag: " + tag + " at offset " + offset);
        }

        byte[] result = new byte[1 + payloadLen];
        reader.seek(offset);
        reader.readFully(result);
        return result;
    }

    private static int checkedLen(long len) throws IOException {
        if (len < 0 || len > Integer.MAX_VALUE - 16)
            throw new IOException("expression record too large: " + len + " bytes");
        return (int) len;
    }

    // --- Binder info conversion helper (for use from Clojure) ---

    /**
     * Convert a binder info keyword to a byte for storage.
     * Accepts Clojure keywords :default, :implicit, :strict-implicit, :inst-implicit.
     */
    public static byte binderInfoToByte(Object bi) {
        if (bi == BINDER_INFOS[BI_DEFAULT]) return BI_DEFAULT;
        if (bi == BINDER_INFOS[BI_IMPLICIT]) return BI_IMPLICIT;
        if (bi == BINDER_INFOS[BI_STRICT_IMPLICIT]) return BI_STRICT_IMPLICIT;
        if (bi == BINDER_INFOS[BI_INST_IMPLICIT]) return BI_INST_IMPLICIT;
        return BI_DEFAULT; // fallback
    }

    // --- Lifecycle ---

    @Override
    public void close() throws IOException {
        if (writer != null) {
            writer.close();
            writer = null;
        }
        if (reader != null) {
            reader.close();
            reader = null;
        }
        if (tempFile != null) {
            tempFile.delete();
        }
    }
}
