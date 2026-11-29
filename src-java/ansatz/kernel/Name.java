// Ansatz kernel — Interned hierarchical names for fast identity comparison.

package ansatz.kernel;

import java.util.concurrent.ConcurrentHashMap;

/**
 * Interned hierarchical name, matching Lean's Name type.
 *
 * <p>Names are immutable and interned: after interning, identity comparison (==)
 * is sufficient for equality. This replaces Clojure's structural vector equality
 * (~80ns) with pointer comparison (~2ns).
 *
 * <p>Variants:
 * <ul>
 *   <li>ANONYMOUS — the root/empty name (singleton)
 *   <li>STR — parent.string (e.g., Nat.add)
 *   <li>NUM — parent.number (e.g., _uniq.42)
 * </ul>
 */
public final class Name {

    public static final byte ANONYMOUS = 0;
    public static final byte STR = 1;
    public static final byte NUM = 2;

    public final byte tag;
    public final int hash;
    public final Name prefix;  // null for anonymous
    public final String str;   // for STR
    public final long num;     // for NUM
    private volatile String cachedString;

    private Name(byte tag, int hash, Name prefix, String str, long num) {
        this.tag = tag;
        this.hash = hash;
        this.prefix = prefix;
        this.str = str;
        this.num = num;
    }

    // --- Singleton anonymous ---

    public static final Name ANONYMOUS_NAME = new Name(ANONYMOUS, 0, null, null, 0);

    // --- Intern table ---

    private static final ConcurrentHashMap<Name, Name> internTable =
        new ConcurrentHashMap<>(65536);

    static {
        internTable.put(ANONYMOUS_NAME, ANONYMOUS_NAME);
    }

    private static Name intern(Name n) {
        Name existing = internTable.putIfAbsent(n, n);
        return existing != null ? existing : n;
    }

    // --- Factories (always return interned instances) ---

    public static Name mkStr(Name prefix, String s) {
        int h = (prefix != null ? prefix.hash : 0) * 31 + s.hashCode();
        Name n = new Name(STR, h, prefix, s, 0);
        return intern(n);
    }

    public static Name mkNum(Name prefix, long i) {
        int h = (prefix != null ? prefix.hash : 0) * 31 + Long.hashCode(i);
        Name n = new Name(NUM, h, prefix, null, i);
        return intern(n);
    }

    /**
     * Parse a dot-separated string into a Name.
     * E.g., "Nat.add" -> mkStr(mkStr(ANONYMOUS, "Nat"), "add")
     * Numeric parts are created with mkNum (e.g., "_uniq.42" -> mkNum(mkStr(ANONYMOUS, "_uniq"), 42)).
     */
    /**
     * A total order on Names by their components, for persisted name keys (store format 3).
     * Unlike an order on rendered strings it never identifies two names — the one-component
     * `«a.b»` and `a.b`, or the string `"42"` and the number `42` — and it allocates nothing.
     * Prefixes first, then the last component: numbers before strings, numbers unsigned,
     * strings by UTF-16 code units; a proper prefix precedes its extensions.
     */
    public static int storeCompare(Name a, Name b) {
        if (a == b) return 0;
        int da = depth(a), db = depth(b);
        Name x = a, y = b;
        for (int d = da; d > db; d--) x = x.prefix;
        for (int d = db; d > da; d--) y = y.prefix;
        int c = compareSameDepth(x, y);
        return c != 0 ? c : Integer.compare(da, db);
    }

    private static int depth(Name n) {
        int d = 0;
        for (Name p = n; p != null && p.tag != ANONYMOUS; p = p.prefix) d++;
        return d;
    }

    private static int compareSameDepth(Name x, Name y) {
        if (x == y || x.tag == ANONYMOUS) return 0;
        int c = compareSameDepth(x.prefix, y.prefix);
        if (c != 0) return c;
        if (x.tag != y.tag) return x.tag == NUM ? -1 : 1;
        return x.tag == NUM ? Long.compareUnsigned(x.num, y.num) : x.str.compareTo(y.str);
    }

    public static Name fromString(String s) {
        Name result = ANONYMOUS_NAME;
        for (String part : s.split("\\.", -1)) {
            if (!part.isEmpty() && isNumeric(part)) {
                result = mkNum(result, Long.parseLong(part));
            } else {
                result = mkStr(result, part);
            }
        }
        return result;
    }

    private static boolean isNumeric(String s) {
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            if (c < '0' || c > '9') return false;
        }
        return true;
    }

    // --- Pre-interned well-known names ---

    public static final Name NAT = fromString("Nat");
    public static final Name NAT_ZERO = fromString("Nat.zero");
    public static final Name NAT_SUCC = fromString("Nat.succ");
    public static final Name NAT_ADD = fromString("Nat.add");
    public static final Name NAT_SUB = fromString("Nat.sub");
    public static final Name NAT_MUL = fromString("Nat.mul");
    public static final Name NAT_DIV = fromString("Nat.div");
    public static final Name NAT_MOD = fromString("Nat.mod");
    public static final Name NAT_POW = fromString("Nat.pow");
    public static final Name NAT_GCD = fromString("Nat.gcd");
    public static final Name NAT_BEQ = fromString("Nat.beq");
    public static final Name NAT_BLE = fromString("Nat.ble");
    public static final Name NAT_LAND = fromString("Nat.land");
    public static final Name NAT_LOR = fromString("Nat.lor");
    public static final Name NAT_XOR = fromString("Nat.xor");
    public static final Name NAT_SHIFT_LEFT = fromString("Nat.shiftLeft");
    public static final Name NAT_SHIFT_RIGHT = fromString("Nat.shiftRight");
    public static final Name NAT_REC = fromString("Nat.rec");

    // Eq
    public static final Name EQ = fromString("Eq");

    public static final Name BOOL_TRUE = fromString("Bool.true");
    public static final Name BOOL_FALSE = fromString("Bool.false");
    public static final Name STRING = fromString("String");
    public static final Name STRING_MK = fromString("String.mk");
    public static final Name STRING_OF_LIST = fromString("String.ofList");
    public static final Name LIST_CONS = fromString("List.cons");
    public static final Name LIST_NIL = fromString("List.nil");
    public static final Name CHAR = fromString("Char");
    public static final Name CHAR_OF_NAT = fromString("Char.ofNat");
    public static final Name OUT_PARAM = fromString("outParam");
    public static final Name SEMI_OUT_PARAM = fromString("semiOutParam");

    public static final Name EAGER_REDUCE = fromString("eagerReduce");

    public static final Name QUOT = fromString("Quot");
    public static final Name QUOT_MK = fromString("Quot.mk");
    public static final Name QUOT_LIFT = fromString("Quot.lift");
    public static final Name QUOT_IND = fromString("Quot.ind");

    // --- Accessors ---

    public boolean isAnonymous() { return tag == ANONYMOUS; }
    public boolean isStr() { return tag == STR; }
    public boolean isNum() { return tag == NUM; }

    // --- Equality and hashing ---

    @Override
    public int hashCode() { return hash; }

    @Override
    public boolean equals(Object obj) {
        if (this == obj) return true;
        if (!(obj instanceof Name)) return false;
        Name o = (Name) obj;
        if (tag != o.tag || hash != o.hash) return false;
        switch (tag) {
            case ANONYMOUS: return true;
            case STR: return str.equals(o.str) && eqPrefix(prefix, o.prefix);
            case NUM: return num == o.num && eqPrefix(prefix, o.prefix);
            default: return false;
        }
    }

    private static boolean eqPrefix(Name a, Name b) {
        if (a == b) return true;
        if (a == null || b == null) return false;
        return a.equals(b);
    }

    // --- Display ---

    @Override
    public String toString() {
        if (tag == ANONYMOUS) return "[anonymous]";
        String cached = cachedString;
        if (cached != null) return cached;
        StringBuilder sb = new StringBuilder();
        appendTo(sb);
        String result = sb.toString();
        cachedString = result;
        return result;
    }

    private void appendTo(StringBuilder sb) {
        if (tag == ANONYMOUS) return;
        if (prefix != null && prefix.tag != ANONYMOUS) {
            prefix.appendTo(sb);
            sb.append('.');
        }
        if (tag == STR) sb.append(str);
        else if (tag == NUM) sb.append(num);
    }

    /** Lean's Name.appendIndexAfter (name::append_after(unsigned)): "_i" after the base name. */
    public Name appendAfter(int i) {
        return appendAfter("_" + i);
    }

    /**
     * Lean's Name.appendAfter (name::append_after(char const*)). Both go through modifyBase:
     * on a hygienic name the suffix goes after the base name and the macro scopes are kept.
     */
    public Name appendAfter(String suffix) {
        if (hasMacroScopes()) {
            java.util.ArrayList<Name> scopes = new java.util.ArrayList<>();
            Name at = this;
            while (at != null && !(at.tag == STR && "_@".equals(at.str))) { scopes.add(at); at = at.prefix; }
            if (at != null && at.prefix != null) {
                Name out = mkStr(at.prefix.appendBase(suffix), "_@");
                for (int k = scopes.size() - 1; k >= 0; k--) {
                    Name c = scopes.get(k);
                    out = c.tag == STR ? mkStr(out, c.str) : mkNum(out, c.num);
                }
                return out;
            }
        }
        return appendBase(suffix);
    }

    private Name appendBase(String suffix) {
        return tag == STR ? mkStr(prefix, str + suffix) : mkStr(this, suffix);
    }

    /** Lean's Name.hasMacroScopes: the last string component is "_hyg". */
    public boolean hasMacroScopes() {
        Name n = this;
        while (n != null && n.tag == NUM) n = n.prefix;
        return n != null && n.tag == STR && "_hyg".equals(n.str);
    }

    /** Lean's name comparison (name::cmp_core): component-wise from the root, a numeral
     *  before a string, strings by their UTF-8 bytes, a proper prefix first. */
    public static int compare(Name a, Name b) {
        java.util.ArrayList<Name> la = limbs(a), lb = limbs(b);
        for (int k = 0; k < la.size() && k < lb.size(); k++) {
            Name x = la.get(k), y = lb.get(k);
            if (x.tag != y.tag) return x.tag == STR ? 1 : -1;
            int c = x.tag == STR ? compareUtf8(x.str, y.str) : Long.compareUnsigned(x.num, y.num);
            if (c != 0) return c;
        }
        return Integer.compare(la.size(), lb.size());
    }

    private static java.util.ArrayList<Name> limbs(Name n) {
        java.util.ArrayList<Name> out = new java.util.ArrayList<>();
        for (Name p = n; p != null && p.tag != ANONYMOUS; p = p.prefix) out.add(p);
        java.util.Collections.reverse(out);
        return out;
    }

    private static int compareUtf8(String a, String b) {
        byte[] x = a.getBytes(java.nio.charset.StandardCharsets.UTF_8), y = b.getBytes(java.nio.charset.StandardCharsets.UTF_8);
        for (int k = 0; k < x.length && k < y.length; k++) {
            int c = Integer.compare(x[k] & 0xff, y[k] & 0xff);
            if (c != 0) return c;
        }
        return Integer.compare(x.length, y.length);
    }

    /**
     * Replace the given prefix if it is a prefix of this name, otherwise return this.
     * Matches Lean's name::replace_prefix.
     */
    public Name replacePrefix(Name prefix, Name newPrefix) {
        if (prefix == null || prefix.isAnonymous()) return this;
        if (this.equals(prefix)) return newPrefix;
        if (this.tag == ANONYMOUS) return this;
        Name newParent = this.prefix != null ? this.prefix.replacePrefix(prefix, newPrefix) : null;
        if (newParent == this.prefix) return this;
        if (tag == STR) return mkStr(newParent, str);
        return mkNum(newParent, num);
    }

    /** Number of interned names (for diagnostics). */
    public static int internedCount() {
        return internTable.size();
    }
}
