package ansatz.kernel;

import clojure.java.api.Clojure;
import clojure.lang.IFn;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/** Reference bindings for the native reductions of a checked import. */
public final class PrimitiveBindings {
    private static final Name LIST = Name.fromString("List");
    private static final Name BOOL = Name.fromString("Bool");
    private static final List<Name> ROOTS = List.of(
        Name.NAT, BOOL, Name.STRING, LIST, Name.STRING_OF_LIST, Name.CHAR_OF_NAT,
        Name.NAT_ADD, Name.NAT_SUB, Name.NAT_MUL, Name.NAT_DIV, Name.NAT_MOD, Name.NAT_POW,
        Name.NAT_GCD, Name.NAT_BEQ, Name.NAT_BLE, Name.NAT_LAND, Name.NAT_LOR, Name.NAT_XOR,
        Name.NAT_SHIFT_LEFT, Name.NAT_SHIFT_RIGHT);
    private static final Map<Name, Long> BITS = new HashMap<>();

    static {
        for (int i = 0; i < ROOTS.size(); i++) BITS.put(ROOTS.get(i), 1L << i);
    }

    private PrimitiveBindings() {}

    /** Primitive roots used to generate the shipped reference export. */
    public static List<Name> roots() { return ROOTS; }

    static long bit(Name name) {
        return BITS.getOrDefault(name, 0L);
    }

    /** Load the reference once, only when a checked environment needs native reduction. */
    private static final class Reference {
        private static final IFn READ = (IFn) Clojure.var("clojure.core", "requiring-resolve")
            .invoke(Clojure.read("ansatz.kernel.primitives/reference-bindings"));
        @SuppressWarnings("unchecked")
        private static final Map<Name, List<List<ConstantInfo>>> BINDINGS =
            (Map<Name, List<List<ConstantInfo>>>) READ.invoke(ROOTS);
    }

    static boolean matches(Env env, Name root) {
        List<List<ConstantInfo>> variants = Reference.BINDINGS.get(root);
        if (variants != null) {
            for (List<ConstantInfo> expected : variants) {
                if (matchesClosure(env, expected)) return true;
            }
        }
        return false;
    }

    private static boolean matchesClosure(Env env, List<ConstantInfo> expected) {
        for (ConstantInfo reference : expected) {
            ConstantInfo actual = env.lookup(reference.name);
            if (actual == null || InductiveImport.difference(reference, actual) != null) return false;
            if (reference.isQuot() && !env.isQuotEnabled()) return false;
        }
        return true;
    }

    static boolean supportsBool(Env env) {
        return env.supportsPrimitive(BOOL);
    }

    static boolean supportsStringExpansion(Env env) {
        return env.supportsPrimitive(Name.STRING)
            && env.supportsPrimitive(Name.STRING_OF_LIST)
            && env.supportsPrimitive(Name.CHAR_OF_NAT)
            && env.supportsPrimitive(LIST)
            && env.supportsPrimitive(Name.NAT);
    }
}
