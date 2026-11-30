// Ansatz kernel — compact Java expression type.
// Replaces PersistentVector-based expressions for ~64% memory reduction.

package ansatz.kernel;

import java.math.BigInteger;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.Objects;

/**
 * Compact, immutable expression node for the Calculus of Inductive Constructions.
 *
 * <p>Single final class with byte tag + packed long metadata + named final fields.
 * JIT can fully inline field access via getfield bytecode (no invokeinterface overhead).
 *
 * <p>Memory layout: 16 (header) + 8 (tag padded) + 8 (data) + 32 (4 refs) + 8 (longVal) = ~72 bytes.
 * Compared to ~200 bytes for PersistentVector + metadata map.
 *
 * <p>Packed {@code data} long layout:
 * <ul>
 *   <li>bits 0-19:  bvarRange (20 bits, max ~1M)
 *   <li>bits 20-51: hash (32 bits)
 *   <li>bit 60:     hasExprMVar
 *   <li>bit 61:     hasMVar
 *   <li>bit 62:     hasFVar
 *   <li>bit 63:     hasLevelParam (sign bit)
 * </ul>
 */
public final class Expr {

    // Tag constants
    public static final byte BVAR = 0;
    public static final byte SORT = 1;
    public static final byte CONST = 2;
    public static final byte APP = 3;
    public static final byte LAM = 4;
    public static final byte FORALL = 5;
    public static final byte LET = 6;
    public static final byte LIT_NAT = 7;
    public static final byte LIT_STR = 8;
    public static final byte MDATA = 9;
    public static final byte PROJ = 10;
    public static final byte FVAR = 11;
    public static final byte MVAR = 12;

    // Bit masks for packed data
    private static final long BVAR_RANGE_MASK = 0xFFFFF; // 20 bits
    private static final long HASH_MASK = 0xFFFFFFFFL;   // 32 bits
    private static final int HASH_SHIFT = 20;
    private static final long HAS_FVAR_BIT = 1L << 62;
    private static final long HAS_MVAR_BIT = 1L << 61; // free bit (52..61 unused by bvarRange/hash)
    private static final long HAS_EXPR_MVAR_BIT = 1L << 60; // Lean Expr.Data.hasExprMVar
    // bit 63 = sign bit, used for hasLevelParam

    public final byte tag;
    public final long data;     // packed: bvarRange | hash | hasFVar | hasLevelParam
    public final Object o0;     // tag-dependent: sub-expr, name, BigInteger, String, etc.
    public final Object o1;     // tag-dependent: sub-expr, levels, etc.
    public final Object o2;     // tag-dependent: body, etc.
    public final Object o3;     // tag-dependent: binderInfo, body, etc.
    public final long longVal;  // bvar idx, fvar id, proj idx

    /**
     * Source-local expression address, for diagnostics only. Independent stores,
     * resolvers and branch snapshots may reuse the same integer for different
     * expressions. This is never an equality or provenance witness. -1 means no
     * source-local address was recorded.
     */
    public int storeId = -1;

    private Expr(byte tag, long data, Object o0, Object o1, Object o2, Object o3, long longVal) {
        this.tag = tag;
        this.data = data;
        this.o0 = o0;
        this.o1 = o1;
        this.o2 = o2;
        this.o3 = o3;
        this.longVal = longVal;
    }

    /**
     * Pointer-equality check matching Lean 4's is_eqp.
     * Only actual Java object identity qualifies, as in Lean's raw-pointer test.
     * Equal distinct objects are handled by structural equality/defeq caches.
     */
    public boolean isEqp(Expr other) {
        return this == other;
    }

    // There is no hash-consing during checking. Lean's kernel has no intern table: pointer
    // sharing comes from shareCommon on the declaration being checked and from the caches
    // handing back the object they stored, and every intermediate term is freed when the last
    // reference goes. The structural caches (ExprMap/ExprPairSet under is_equal) make a
    // structurally equal term as good as a pointer-equal one for a cache hit. An intern table
    // instead retained every term ever built during a check — 18 M nodes and 20 M map entries
    // on localCohomology.diagramComp.

    // --- Packed data helpers ---

    private static long packData(long bvarRange, int hash, boolean hasFVar, boolean hasMVar, boolean hasLevelParam) {
        return packData(bvarRange, hash, hasFVar, hasMVar, false, hasLevelParam);
    }

    /** {@code hasExprMVar} implies {@code hasMVar}: an expression metavariable is a metavariable. */
    private static long packData(long bvarRange, int hash, boolean hasFVar, boolean hasMVar,
                                 boolean hasExprMVar, boolean hasLevelParam) {
        return (bvarRange & BVAR_RANGE_MASK)
             | (((long) hash & HASH_MASK) << HASH_SHIFT)
             | (hasFVar ? HAS_FVAR_BIT : 0L)
             | (hasMVar || hasExprMVar ? HAS_MVAR_BIT : 0L)
             | (hasExprMVar ? HAS_EXPR_MVAR_BIT : 0L)
             | (hasLevelParam ? Long.MIN_VALUE : 0L); // bit 63
    }

    /** The has-expression-metavariable bit of a child. */
    private static boolean emv(Expr e) {
        return (e.data & HAS_EXPR_MVAR_BIT) != 0;
    }

    /** True iff any level in the CONST level list contains a universe parameter. */
    private static boolean levelsHaveParam(Object levels) {
        if (levels == null) return false;
        if (levels instanceof LevelList) levels = ((LevelList) levels).arr;
        if (levels instanceof Object[]) {
            for (Object l : (Object[]) levels) if (l != null && Level.hasParam((Level) l)) return true;
            return false;
        }
        if (levels instanceof java.util.List) {
            for (Object l : (java.util.List<?>) levels) if (l != null && Level.hasParam((Level) l)) return true;
            return false;
        }
        if (levels instanceof clojure.lang.IPersistentVector) {
            clojure.lang.IPersistentVector v = (clojure.lang.IPersistentVector) levels;
            for (int i = 0; i < v.count(); i++) { Object l = v.nth(i); if (l != null && Level.hasParam((Level) l)) return true; }
            return false;
        }
        return false;
    }

    /** True iff any level in the CONST level list contains a metavariable. */
    private static boolean levelsHaveMVar(Object levels) {
        if (levels == null) return false;
        if (levels instanceof LevelList) levels = ((LevelList) levels).arr;
        if (levels instanceof Object[]) {
            for (Object l : (Object[]) levels) if (l != null && Level.hasMVar((Level) l)) return true;
            return false;
        }
        if (levels instanceof java.util.List) {
            for (Object l : (java.util.List<?>) levels) if (l != null && Level.hasMVar((Level) l)) return true;
            return false;
        }
        if (levels instanceof clojure.lang.IPersistentVector) {
            clojure.lang.IPersistentVector v = (clojure.lang.IPersistentVector) levels;
            for (int i = 0; i < v.count(); i++) { Object l = v.nth(i); if (l != null && Level.hasMVar((Level) l)) return true; }
            return false;
        }
        return false;
    }

    // --- Metadata extraction ---

    /** Upper bound on loose de Bruijn indices. 0 means no loose bvars. */
    public long bvarRange() {
        return data & BVAR_RANGE_MASK;
    }

    /** Does this expression contain any free variable? */
    public boolean hasFVar() {
        return (data & HAS_FVAR_BIT) != 0;
    }

    /** Does this expression contain any (expression- or universe-level) metavariable?
     *  O(1) — computed compositionally at construction, like Lean's Expr.hasMVar. */
    public boolean hasMVar() {
        return (data & HAS_MVAR_BIT) != 0;
    }

    /**
     * Lean's Expr.hasExprMVar: an expression metavariable occurs (universe metavariables do not
     * count). O(1) — computed compositionally at construction, like Lean's Expr.mkData.
     */
    public boolean hasExprMVar() {
        return (data & HAS_EXPR_MVAR_BIT) != 0;
    }

    public static boolean hasExprMVar(Expr e) {
        return e.hasExprMVar();
    }

    /** Does this expression contain any universe level parameter? */
    public boolean hasLevelParam() {
        return data < 0; // bit 63 = sign bit
    }

    // --- Hash and equality ---
    //
    // Structural equality and hash. Used by HashMap-based caches in TypeChecker
    // and Reducer. After shareCommon(), identity-equal sub-expressions make
    // these comparisons fast (the `this == obj` check fires immediately).
    //
    // The structuralHash() method is also exposed separately for use in factory
    // methods that need to compute the hash during construction.

    @Override
    public int hashCode() {
        return (int) ((data >>> HASH_SHIFT) & HASH_MASK);
    }

    /** Alias for hashCode() — makes intent explicit in factory methods. */
    public int structuralHash() {
        return hashCode();
    }

    /**
     * Structural hash for a CONST's level list, consistent across Object[], List, and
     * IPersistentVector representations.  After level normalization, levels may be stored
     * as a fresh Object[] whose identity hash differs from a structurally-equal List —
     * causing the intern table to miss.  This helper ensures consistent hashing.
     */
    static int levelsHashCode(Object levels) {
        if (levels == null) return 0;
        if (levels instanceof LevelList) levels = ((LevelList) levels).arr;
        if (levels instanceof Object[]) {
            Object[] arr = (Object[]) levels;
            int h = 1;
            for (Object e : arr) h = 31 * h + (e == null ? 0 : e.hashCode());
            return h;
        }
        // java.util.List (Arrays.asList, etc.) and IPersistentVector both have
        // structural hashCode matching the formula above.
        return levels.hashCode();
    }

    /**
     * Structural equality for CONST level lists, consistent across representation types.
     */
    static boolean levelsEquals(Object a, Object b) {
        if (a == b) return true;
        if (a == null || b == null) return false;
        if (a instanceof LevelList) a = ((LevelList) a).arr;
        if (b instanceof LevelList) b = ((LevelList) b).arr;
        if (a instanceof Object[] && b instanceof Object[]) {
            Object[] aa = (Object[]) a, ab = (Object[]) b;
            if (aa.length != ab.length) return false;
            for (int i = 0; i < aa.length; i++) if (!aa[i].equals(ab[i])) return false;
            return true;
        }
        if (a instanceof Object[]) return mixedLevelsEquals((Object[]) a, b);
        if (b instanceof Object[]) return mixedLevelsEquals((Object[]) b, a);
        return Objects.equals(a, b); // List / IPersistentVector structural equals
    }

    private static boolean mixedLevelsEquals(Object[] arr, Object other) {
        if (other instanceof java.util.List) {
            java.util.List<?> lst = (java.util.List<?>) other;
            if (lst.size() != arr.length) return false;
            for (int i = 0; i < arr.length; i++) if (!arr[i].equals(lst.get(i))) return false;
            return true;
        }
        if (other instanceof clojure.lang.IPersistentVector) {
            clojure.lang.IPersistentVector v = (clojure.lang.IPersistentVector) other;
            if (v.count() != arr.length) return false;
            for (int i = 0; i < arr.length; i++) if (!arr[i].equals(v.nth(i))) return false;
            return true;
        }
        return false;
    }

    @Override
    public boolean equals(Object obj) {
        if (this == obj) return true;
        if (!(obj instanceof Expr)) return false;
        Expr o = (Expr) obj;
        if (tag != o.tag) return false;
        // Fast reject: if packed data differs (hash + bvarRange + flags), almost certainly not equal.
        if (data != o.data) return false;
        switch (tag) {
            case BVAR:    return longVal == o.longVal;
            case SORT:    return Objects.equals(o0, o.o0);
            case CONST:   return Objects.equals(o0, o.o0) && levelsEquals(o1, o.o1);
            case APP:     return Objects.equals(o0, o.o0) && Objects.equals(o1, o.o1);
            case LAM:     return Objects.equals(o0, o.o0) && Objects.equals(o1, o.o1)
                              && Objects.equals(o2, o.o2) && Objects.equals(o3, o.o3);
            case FORALL:  return Objects.equals(o0, o.o0) && Objects.equals(o1, o.o1)
                              && Objects.equals(o2, o.o2) && Objects.equals(o3, o.o3);
            case LET:     return Objects.equals(o0, o.o0) && Objects.equals(o1, o.o1)
                              && Objects.equals(o2, o.o2) && Objects.equals(o3, o.o3)
                              && longVal == o.longVal;
            case LIT_NAT: return Objects.equals(o0, o.o0);
            case LIT_STR: return Objects.equals(o0, o.o0);
            case MDATA:   return Objects.equals(o0, o.o0) && Objects.equals(o1, o.o1);
            case PROJ:    return Objects.equals(o0, o.o0) && Objects.equals(o1, o.o1) && longVal == o.longVal;
            case FVAR:    return longVal == o.longVal;
            case MVAR:    return longVal == o.longVal;
            default:      return false;
        }
    }

    @Override
    public String toString() {
        switch (tag) {
            case BVAR:    return "(bvar " + longVal + ")";
            case SORT:    return "(sort " + o0 + ")";
            case CONST:   return "(const " + o0 + " " + o1 + ")";
            case APP:     return "(app " + o0 + " " + o1 + ")";
            case LAM:     return "(lam " + o0 + " " + o1 + " " + o2 + " " + o3 + ")";
            case FORALL:  return "(forall " + o0 + " " + o1 + " " + o2 + " " + o3 + ")";
            case LET:     return "(let " + o0 + " " + o1 + " " + o2 + " " + o3 + ")";
            case LIT_NAT: return "(lit-nat " + o0 + ")";
            case LIT_STR: return "(lit-str " + o0 + ")";
            case MDATA:   return "(mdata " + o0 + " " + o1 + ")";
            case PROJ:    return "(proj " + o0 + " " + longVal + " " + o1 + ")";
            case FVAR:    return "(fvar " + longVal + ")";
            case MVAR:    return "(mvar " + longVal + ")";
            default:      return "(unknown-expr)";
        }
    }

    // --- Static factory methods ---
    // Each computes bvarRange, hasFVar, hasLevelParam metadata compositionally,
    // then packs into the data long with a hash.

    /** Bound variable (de Bruijn index). */
    public static Expr bvar(long idx) {
        // Lean's Expr.mkData: the loose bound variable range (idx + 1) must fit its 20 bits
        if (idx < 0 || idx >= BVAR_RANGE_MASK)
            throw new IllegalArgumentException("bound variable index is too big: " + idx);
        int h = Long.hashCode(idx) * 31 + BVAR;
        long d = packData(idx + 1, h, false, false, false);
        return new Expr(BVAR, d, null, null, null, null, idx);
    }

    /** Normalize all universe levels in an expression tree.
     *  Ensures equivalent levels produce structurally identical Level objects,
     *  so that Expr pointer equality (via intern table) works for expressions
     *  with equivalent-but-differently-structured levels. */
    public static Expr normalizeExprLevels(Expr e) {
        return normalizeExprLevelsGo(e, new IdentityHashMap<>(256));
    }

    private static Expr normalizeExprLevelsGo(Expr e, IdentityHashMap<Expr, Expr> visited) {
        Expr cached = visited.get(e);
        if (cached != null) return cached;
        Expr result;
        switch (e.tag) {
            case SORT: {
                Level l = (Level) e.o0;
                Level norm = Level.simplify(l);
                result = (norm == l) ? e : sort(norm, e.hasLevelParam());
                break;
            }
            case CONST: {
                Object levels = e.o1;
                if (levels instanceof LevelList) levels = ((LevelList) levels).arr;
                boolean changed = false;
                if (levels instanceof Object[]) {
                    Object[] arr = (Object[]) levels;
                    Object[] norm = null;
                    for (int i = 0; i < arr.length; i++) {
                        Level simplified = Level.simplify((Level) arr[i]);
                        if (simplified != arr[i]) {
                            if (norm == null) norm = arr.clone();
                            norm[i] = simplified;
                            changed = true;
                        }
                    }
                    if (changed) {
                        result = mkConstOwned(e.o0, norm);
                    } else {
                        result = e;
                    }
                } else if (levels instanceof clojure.lang.IPersistentVector) {
                    clojure.lang.IPersistentVector v = (clojure.lang.IPersistentVector) levels;
                    Object[] norm = new Object[v.count()];
                    for (int i = 0; i < v.count(); i++) {
                        Level simplified = Level.simplify((Level) v.nth(i));
                        norm[i] = simplified;
                        if (simplified != v.nth(i)) changed = true;
                    }
                    result = changed ? mkConstOwned(e.o0, norm) : e;
                } else {
                    result = e;
                }
                break;
            }
            case APP: {
                Expr fn = normalizeExprLevelsGo((Expr) e.o0, visited);
                Expr arg = normalizeExprLevelsGo((Expr) e.o1, visited);
                result = (fn == e.o0 && arg == e.o1) ? e : app(fn, arg);
                break;
            }
            case LAM: {
                Expr type = normalizeExprLevelsGo((Expr) e.o1, visited);
                Expr body = normalizeExprLevelsGo((Expr) e.o2, visited);
                result = (type == e.o1 && body == e.o2) ? e : lam(e.o0, type, body, e.o3);
                break;
            }
            case FORALL: {
                Expr type = normalizeExprLevelsGo((Expr) e.o1, visited);
                Expr body = normalizeExprLevelsGo((Expr) e.o2, visited);
                result = (type == e.o1 && body == e.o2) ? e : forall(e.o0, type, body, e.o3);
                break;
            }
            case PROJ: {
                Expr struct = normalizeExprLevelsGo((Expr) e.o1, visited);
                result = (struct == e.o1) ? e : proj(e.o0, e.longVal, struct);
                break;
            }
            default:
                result = e;
        }
        visited.put(e, result);
        return result;
    }

    /** Sort (universe). Prop = sort(zero), Type u = sort(succ u). The has-level-parameter
     *  flag is derived from the level, like Lean's Expr.mkData; the boolean argument is ignored
     *  (a caller-supplied flag that disagreed with the level made instantiation skip it). */
    public static Expr sort(Object level, boolean ignoredLevelHasParam) {
        return sort(level);
    }

    public static Expr sort(Object level) {
        int h = Objects.hashCode(level) * 31 + SORT;
        boolean lvl = level instanceof Level;
        long d = packData(0, h, false, lvl && Level.hasMVar((Level) level), lvl && Level.hasParam((Level) level));
        return new Expr(SORT, d, level, null, null, null, 0);
    }

    /** Reference to a global constant with universe level arguments. The has-level-parameter
     *  flag is derived from the levels; the boolean argument is ignored. */
    public static Expr mkConst(Object name, Object levels, boolean ignoredLevelsHaveParam) {
        return mkConst(name, levels);
    }

    public static Expr mkConst(Object name, Object levels) {
        return mkConstOwned(name, snapshotLevels(levels));
    }

    private static final Object[] NO_LEVELS = new Object[0];

    /** An immutable view of a level list: a caller's mutable array or list is copied (the empty
     *  list is one shared array); persistent vectors are kept. The hash and the flags are computed
     *  from what the node stores, so a caller reusing its array cannot make them disagree. */
    private static Object snapshotLevels(Object levels) {
        if (levels instanceof LevelList) return levels;   // already immutable
        if (levels instanceof Object[]) {
            Object[] a = (Object[]) levels;
            return a.length == 0 ? NO_LEVELS : a.clone();
        }
        if (levels instanceof java.util.List && !(levels instanceof clojure.lang.IPersistentCollection)) {
            java.util.List<?> l = (java.util.List<?>) levels;
            return l.isEmpty() ? NO_LEVELS : l.toArray();
        }
        return levels;
    }

    /** mkConst for a level container the caller owns and never mutates (a fresh array, or the
     *  levels of an existing node): no copy. Kernel-internal. */
    static Expr mkConstOwned(Object name, Object levels) {
        // the node exposes its levels through the public field o1: an array is wrapped
        // read-only (LevelList), so no caller can change a node the caches hold
        if (levels instanceof Object[]) levels = LevelList.owned((Object[]) levels);
        // Use structural hash for levels so CONSTs with equal level contents (but
        // different Object[] instances — common after normalization) hash to the same
        // bucket and are recognized as equal by the intern table.
        int h = (Objects.hashCode(name) * 31 + levelsHashCode(levels)) * 31 + CONST;
        long d = packData(0, h, false, levelsHaveMVar(levels), levelsHaveParam(levels));
        return new Expr(CONST, d, name, levels, null, null, 0);
    }

    /** Function application (curried). */
    public static Expr app(Expr fn, Expr arg) {
        long br = Math.max(fn.bvarRange(), arg.bvarRange());
        boolean fv = fn.hasFVar() || arg.hasFVar();
        boolean lp = fn.hasLevelParam() || arg.hasLevelParam();
        boolean mv = fn.hasMVar() || arg.hasMVar();
        boolean em = emv(fn) || emv(arg);
        int h = (fn.structuralHash() * 31 + arg.structuralHash()) * 31 + APP;
        long d = packData(br, h, fv, mv, em, lp);
        return new Expr(APP, d, fn, arg, null, null, 0);
    }

    // The stored hash is Lean's (Expr.lean `Expr.mkData`): a binder or let hashes its type,
    // value and body only — never the binder name or info — and mdata hashes the inner
    // expression only. That is what makes it usable by every kernel cache: Lean's `is_equal`
    // (LeanExprKey.exprEquals) ignores binder names and info, and a cache may reject on
    // `hash(a) != hash(b)` only if equal terms always hash equal. Expr.equals (used by
    // intern/shareCommon, Lean's `expr_bi_map`) is the stricter predicate over the same hash.
    /**
     * A binder name as Lean's {@code Expr.lam/forallE/letE binderName : Name}. Every binder
     * carries a {@link Name}: a Name is kept, a String is the atomic name of that one component
     * (the surface spells binder names as strings and symbols — "x", "h.1" — and the export
     * writer has always written them as one-component names), and null is
     * {@code Name.anonymous}. Anything else is refused. The kernel's own rebuilds pass the Name
     * they read, so they pay one instanceof test.
     */
    public static Name binderName(Object name) {
        if (name instanceof Name) return (Name) name;
        if (name == null) return Name.ANONYMOUS_NAME;
        if (name instanceof String) return Name.mkStr(Name.ANONYMOUS_NAME, (String) name);
        throw new IllegalArgumentException("a binder name must be a Name or a String, got "
            + name.getClass().getName() + ": " + name);
    }

    /** Lambda abstraction. */
    public static Expr lam(Object name, Expr type, Expr body, Object binderInfo) {
        Name n = binderName(name);
        long bodyRange = body.bvarRange();
        long br = Math.max(type.bvarRange(), bodyRange > 0 ? bodyRange - 1 : 0);
        boolean fv = type.hasFVar() || body.hasFVar();
        boolean lp = type.hasLevelParam() || body.hasLevelParam();
        boolean mv = type.hasMVar() || body.hasMVar();
        boolean em = emv(type) || emv(body);
        int h = (type.structuralHash() * 31 + body.structuralHash()) * 31 + LAM;
        long d = packData(br, h, fv, mv, em, lp);
        return new Expr(LAM, d, n, type, body, binderInfo, 0);
    }

    /** Pi type / dependent function type. */
    public static Expr forall(Object name, Expr type, Expr body, Object binderInfo) {
        Name n = binderName(name);
        long bodyRange = body.bvarRange();
        long br = Math.max(type.bvarRange(), bodyRange > 0 ? bodyRange - 1 : 0);
        boolean fv = type.hasFVar() || body.hasFVar();
        boolean lp = type.hasLevelParam() || body.hasLevelParam();
        boolean mv = type.hasMVar() || body.hasMVar();
        boolean em = emv(type) || emv(body);
        int h = (type.structuralHash() * 31 + body.structuralHash()) * 31 + FORALL;
        long d = packData(br, h, fv, mv, em, lp);
        return new Expr(FORALL, d, n, type, body, binderInfo, 0);
    }

    /** Let binding with type annotation. */
    public static Expr mkLet(Object name, Expr type, Expr value, Expr body) {
        return mkLet(name, type, value, body, false);
    }

    /**
     * Let with Lean's `nondep` flag (Expr.letE … nondep, lean4#8751): kept in `longVal` (1 = nondep).
     * Like Lean, the flag takes part in structural equality (expr_eq_fn) but not in the hash.
     */
    public static Expr mkLet(Object name, Expr type, Expr value, Expr body, boolean nondep) {
        Name n = binderName(name);
        long bodyRange = body.bvarRange();
        long br = Math.max(Math.max(type.bvarRange(), value.bvarRange()),
                           bodyRange > 0 ? bodyRange - 1 : 0);
        boolean fv = type.hasFVar() || value.hasFVar() || body.hasFVar();
        boolean lp = type.hasLevelParam() || value.hasLevelParam() || body.hasLevelParam();
        boolean mv = type.hasMVar() || value.hasMVar() || body.hasMVar();
        boolean em = emv(type) || emv(value) || emv(body);
        int h = ((type.structuralHash() * 31 + value.structuralHash()) * 31 + body.structuralHash()) * 31 + LET;
        long d = packData(br, h, fv, mv, em, lp);
        return new Expr(LET, d, n, type, value, body, nondep ? 1 : 0);
    }

    /** The `nondep` flag of a let. */
    public boolean isLetNondep() { return tag == LET && longVal != 0; }

    /** Lean's update_let: the same binder (name, nondep) over new children; `e` itself when
     *  nothing changed. */
    public static Expr updateLet(Expr e, Expr type, Expr value, Expr body) {
        if (type == e.o1 && value == e.o2 && body == e.o3) return e;
        return mkLet(e.o0, type, value, body, e.longVal != 0);
    }

    /**
     * Natural number literal. Always stores value as BigInteger for consistent equality.
     *
     * <p>Lean's {@code Literal.natVal} has type {@code Nat}, so a negative Nat literal cannot be
     * expressed. The kernel's literal reasoning (the GMP-style Nat extension, {@code Nat.succ n}
     * as {@code n+1}, nat_lit_to_constructor) depends on it: with a negative value
     * {@code Nat.succ (lit -1)} reduces to {@code 0}, and {@code Nat.succ_ne_zero} proves
     * {@code False}. Refused here, the single construction point, so no deserializer, import or
     * tactic can build one.
     */
    public static Expr litNat(Object n) {
        BigInteger val;
        if (n instanceof BigInteger) {
            val = (BigInteger) n;
        } else if (n instanceof clojure.lang.BigInt) {
            val = ((clojure.lang.BigInt) n).toBigInteger();
        } else if (n instanceof Number) {
            val = BigInteger.valueOf(((Number) n).longValue());
        } else {
            val = new BigInteger(n.toString());
        }
        if (val.signum() < 0)
            throw new IllegalArgumentException(
                "a Nat literal must be non-negative (Lean's Literal.natVal : Nat), got " + val);
        int h = val.hashCode() * 31 + LIT_NAT;
        long d = packData(0, h, false, false, false);
        return new Expr(LIT_NAT, d, val, null, null, null, 0);
    }

    /** String literal. */
    public static Expr litStr(String s) {
        int h = s.hashCode() * 31 + LIT_STR;
        long d = packData(0, h, false, false, false);
        return new Expr(LIT_STR, d, s, null, null, null, 0);
    }

    /** Metadata annotation (definitionally transparent). */
    public static Expr mdata(Object data, Expr expr) {
        int h = expr.structuralHash() * 31 + MDATA;
        long dd = packData(expr.bvarRange(), h, expr.hasFVar(), expr.hasMVar(), emv(expr), expr.hasLevelParam());
        return new Expr(MDATA, dd, data, expr, null, null, 0);
    }

    /** Structure projection. The field index is Lean's `Nat`: a negative index is refused. */
    public static Expr proj(Object typeName, long idx, Expr struct) {
        if (idx < 0)
            throw new IllegalArgumentException(
                "a projection index must be non-negative (Lean's Expr.proj takes a Nat), got " + idx);
        int h = (Objects.hashCode(typeName) * 31 + Long.hashCode(idx) * 17
                + struct.structuralHash()) * 31 + PROJ;
        long d = packData(struct.bvarRange(), h, struct.hasFVar(), struct.hasMVar(), emv(struct), struct.hasLevelParam());
        return new Expr(PROJ, d, typeName, struct, null, null, idx);
    }

    /** Free variable with unique numeric id. Interned for pointer sharing. */
    public static Expr fvar(long id) {
        int h = Long.hashCode(id) * 31 + FVAR;
        long d = packData(0, h, true, false, false);
        return new Expr(FVAR, d, null, null, null, null, id);
    }

    /** Metavariable with unique numeric id. Interned for pointer sharing.
     *  NOT affected by abstract1 (HAS_FVAR_BIT is false). */
    public static Expr mvar(long id) {
        int h = Long.hashCode(id) * 31 + MVAR;
        // MVAR does NOT set HAS_FVAR_BIT — this ensures abstract1 skips it
        long d = packData(0, h, false, true, true, false);
        return new Expr(MVAR, d, null, null, null, null, id);
    }

    /**
     * Share common sub-expressions (hash consing).
     * Walks the expression tree bottom-up, deduplicating structurally equal sub-expressions
     * so they share identity. This matches Lean 4's sharecommon_persistent_fn.
     * After sharing, identity-based caches (IdentityHashMap) and pointer equality (==)
     * become much more effective.
     */
    public static Expr shareCommon(Expr e) {
        java.util.HashMap<Expr, Expr> cache = new java.util.HashMap<>();
        java.util.IdentityHashMap<Expr, Expr> visited = new java.util.IdentityHashMap<>();
        return shareCommonGo(e, cache, visited);
    }

    /**
     * Share common sub-expressions across multiple expression trees.
     * Call with the same cache/visited maps to share identity between
     * e.g. a declaration's type and value.
     */
    public static Expr shareCommon(Expr e, java.util.HashMap<Expr, Expr> cache,
                                    java.util.IdentityHashMap<Expr, Expr> visited) {
        return shareCommonGo(e, cache, visited);
    }

    private static Expr shareCommonGo(Expr e, java.util.HashMap<Expr, Expr> cache,
                                       java.util.IdentityHashMap<Expr, Expr> visited) {
        // Fast path: already visited this exact object
        Expr v = visited.get(e);
        if (v != null) return v;

        Expr result;
        switch (e.tag) {
            case BVAR: case SORT: case CONST: case LIT_NAT: case LIT_STR: case FVAR: case MVAR:
                result = e;
                break;
            case APP: {
                Expr fn = shareCommonGo((Expr) e.o0, cache, visited);
                Expr arg = shareCommonGo((Expr) e.o1, cache, visited);
                result = (fn == e.o0 && arg == e.o1) ? e : app(fn, arg);
                break;
            }
            case LAM: {
                Expr type = shareCommonGo((Expr) e.o1, cache, visited);
                Expr body = shareCommonGo((Expr) e.o2, cache, visited);
                result = (type == e.o1 && body == e.o2) ? e : lam(e.o0, type, body, e.o3);
                break;
            }
            case FORALL: {
                Expr type = shareCommonGo((Expr) e.o1, cache, visited);
                Expr body = shareCommonGo((Expr) e.o2, cache, visited);
                result = (type == e.o1 && body == e.o2) ? e : forall(e.o0, type, body, e.o3);
                break;
            }
            case LET: {
                Expr type = shareCommonGo((Expr) e.o1, cache, visited);
                Expr value = shareCommonGo((Expr) e.o2, cache, visited);
                Expr body = shareCommonGo((Expr) e.o3, cache, visited);
                result = updateLet(e, type, value, body);
                break;
            }
            case MDATA: {
                Expr inner = shareCommonGo((Expr) e.o1, cache, visited);
                result = (inner == e.o1) ? e : mdata(e.o0, inner);
                break;
            }
            case PROJ: {
                Expr struct = shareCommonGo((Expr) e.o1, cache, visited);
                result = (struct == e.o1) ? e : proj(e.o0, e.longVal, struct);
                break;
            }
            default:
                result = e;
        }
        // Preserve an available diagnostic address on rebuilt expressions.
        // The address grants no identity, source-domain or equality guarantee.
        if (result != e && result.storeId < 0 && e.storeId >= 0) {
            result.storeId = e.storeId;
        }
        // Intern: if we've seen a structurally equal expression, reuse it
        Expr existing = cache.putIfAbsent(result, result);
        Expr canonical = existing != null ? existing : result;
        // Preserve diagnostic metadata when the canonical node has none.
        if (canonical.storeId < 0 && e.storeId >= 0) {
            canonical.storeId = e.storeId;
        }
        visited.put(e, canonical);
        return canonical;
    }
}
