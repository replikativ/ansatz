// Ansatz kernel — Persistent (immutable) environment.

package ansatz.kernel;

import java.lang.ref.SoftReference;
import java.util.concurrent.ConcurrentHashMap;

/**
 * Persistent kernel environment storing declarations.
 *
 * Design (following Lean 4's persistent data structures with shared cache):
 * - locals: Clojure PersistentHashMap — immutable, per-context additions
 * - sharedCache: ConcurrentHashMap<Name, SoftReference<ConstantInfo>> — GC-managed cache
 * - externalLookup: pure function to konserve/flatstore (read-only)
 * - visibilityCheck: optional staged-admission predicate checked before cache
 *
 * addConstant() returns a NEW Env (structural sharing via PersistentHashMap).
 * sharedCache uses SoftReferences so the JVM can reclaim cold declarations under
 * memory pressure. Re-fetching from the PSS/filestore is cheap (B-tree + LRU disk cache).
 * Fork is free — persistent map is already shared.
 */
public final class Env {

    // Locally added constants (immutable persistent map: Name → ConstantInfo)
    private final clojure.lang.IPersistentMap locals;

    // Shared cache for external lookups (SoftReference allows GC to reclaim under pressure)
    // Safe to share across forks/views only while externalLookup identity is unchanged.
    private final ConcurrentHashMap<Name, SoftReference<ConstantInfo>> sharedCache;

    private final boolean quotEnabled;
    private byte quotPackage;   // isQuotEnabled's memo: 0 unknown, 1 present, 2 absent (a benign race)

    /**
     * Optional external lookup function for PSS-backed environments.
     * Pure: takes a Name, returns a ConstantInfo or null. Its declaration view
     * must remain stable for the lifetime of every Env retaining this function.
     */
    private final clojure.lang.IFn externalLookup;
    private final int externalSize;
    private final clojure.lang.IFn visibilityCheck;

    /**
     * Environment extensions (Lean 4's EnvironmentExtension): a persistent map keyword → state,
     * carried with the immutable env so extensions branch/fork with it via structural sharing.
     * Holds the data that augments the kernel — simp lemma set, codegen lowerings, the optimizer
     * hook, inherited @[simp]/@[csimp]/@[extern] attributes — without a separate global atom that
     * could desync from the env it describes. Preserved by every wither (addConstant, etc.).
     */
    private final clojure.lang.IPersistentMap extensions;

    private final boolean primitiveBootstrap;
    private final Env trustedPrimitiveBindings;
    private volatile long canonicalPrimitives;
    private volatile long unavailablePrimitives;

    // Private constructor — use factory methods
    private Env(clojure.lang.IPersistentMap locals,
                ConcurrentHashMap<Name, SoftReference<ConstantInfo>> sharedCache,
                boolean quotEnabled,
                clojure.lang.IFn externalLookup,
                int externalSize,
                clojure.lang.IFn visibilityCheck,
                clojure.lang.IPersistentMap extensions,
                boolean primitiveBootstrap, Env trustedPrimitiveBindings, long canonicalPrimitives) {
        this.locals = locals;
        this.sharedCache = sharedCache;
        this.quotEnabled = quotEnabled;
        this.externalLookup = externalLookup;
        this.externalSize = externalSize;
        this.visibilityCheck = visibilityCheck;
        this.extensions = extensions;
        this.primitiveBootstrap = primitiveBootstrap;
        this.trustedPrimitiveBindings = trustedPrimitiveBindings;
        this.canonicalPrimitives = canonicalPrimitives;
    }

    /** Create an empty environment (no external lookup). */
    public Env() {
        this(clojure.lang.PersistentHashMap.EMPTY,
             new ConcurrentHashMap<>(),
             false, null, 0, null,
             clojure.lang.PersistentHashMap.EMPTY, false, null, 0);
    }

    /** Only for replaying an already trusted, captured prelude. Seal before returning it to callers. */
    public static Env trustedPrimitiveBootstrap() {
        return new Env(clojure.lang.PersistentHashMap.EMPTY, new ConcurrentHashMap<>(),
                       false, null, 0, null, clojure.lang.PersistentHashMap.EMPTY, true, null, 0);
    }

    /** Explicit trust in the bindings of this snapshot, without granting trust to later additions. */
    public Env withTrustedPrimitiveBindings() {
        if (isStaged()) throw new IllegalStateException("A staged environment is not a trusted snapshot");
        return new Env(locals, sharedCache, quotEnabled, externalLookup, externalSize, visibilityCheck,
                       extensions, false, this, 0);
    }

    boolean supportsPrimitive(Name name) {
        if (primitiveBootstrap) return true;
        long bit = PrimitiveBindings.bit(name);
        if (bit == 0) return false;
        if ((canonicalPrimitives & bit) != 0) return true;
        if ((unavailablePrimitives & bit) != 0) return false;
        if (lookup(name) == null) return false;
        boolean supported = trustedPrimitiveBindings != null && trustedPrimitiveBindings.lookup(name) != null
            || PrimitiveBindings.matches(this, name);
        // A staged verifier reuses the same Env as its visible prefix changes.
        // Memoized successes can follow immutable additions, never sibling forks or visibility changes.
        if (!isStaged()) {
            if (supported) canonicalPrimitives |= bit;
            else unavailablePrimitives |= bit;
        }
        return supported;
    }

    /**
     * Set external lookup. Returns a NEW Env (immutable). A different lookup
     * function gets an isolated cache; an explicitly uncached view stays uncached.
     */
    public Env withExternalLookup(clojure.lang.IFn lookupFn, int size) {
        return new Env(locals, cacheForExternalLookup(lookupFn), quotEnabled, lookupFn, size, null,
                       extensions, false, null, 0);
    }

    /**
     * Set external lookup with an admission-order visibility predicate.
     *
     * The predicate is checked before the shared cache, so cached declarations
     * cannot bypass staged verification. Visible declarations are still cached,
     * matching Lean's in-memory environment and preserving pointer-stable
     * repeated lookups for IdentityHashMap-based kernel caches. Sharing is
     * restricted to the same lookup function; changing visibility alone is safe
     * because its predicate is checked before every external cache hit.
     */
    public Env withExternalLookupFiltered(clojure.lang.IFn lookupFn,
                                          int size,
                                          clojure.lang.IFn visibilityCheck) {
        return new Env(locals, cacheForExternalLookup(lookupFn), quotEnabled, lookupFn, size, visibilityCheck,
                       extensions, false, null, 0);
    }

    private ConcurrentHashMap<Name, SoftReference<ConstantInfo>> cacheForExternalLookup(clojure.lang.IFn lookupFn) {
        if (sharedCache == null || externalLookup == lookupFn) return sharedCache;
        return new ConcurrentHashMap<>();
    }

    /**
     * Set external lookup without the shared ConstantInfo cache.
     */
    public Env withExternalLookupUncached(clojure.lang.IFn lookupFn, int size) {
        return new Env(locals, null, quotEnabled, lookupFn, size, null, extensions, false, null, 0);
    }

    public ConstantInfo lookup(Name name) {
        // 1. Check locals (immutable, per-context)
        Object local = locals.valAt(name);
        if (local != null) return (ConstantInfo) local;
        // Staged verification must reject not-yet-admitted constants even if
        // they were cached by a different view of the same environment.
        if (visibilityCheck != null && !truthy(visibilityCheck.invoke(name))) {
            return null;
        }
        // 2. Check shared cache — SoftReference may have been cleared under GC pressure
        if (sharedCache != null) {
            SoftReference<ConstantInfo> ref = sharedCache.get(name);
            if (ref != null) {
                ConstantInfo cached = ref.get();
                if (cached != null) return cached;
                // Ref was cleared — fall through to re-fetch
            }
        }
        // 3. External lookup + cache
        if (externalLookup != null) {
            Object result = externalLookup.invoke(name);
            if (result instanceof ConstantInfo) {
                ConstantInfo ext = (ConstantInfo) result;
                // the declaration found under a name is that name's declaration, never an alias
                if (!name.equals(ext.name))
                    throw new RuntimeException("external lookup of '" + name + "' returned the declaration '" + ext.name + "'");
                if (sharedCache != null) {
                    sharedCache.put(ext.name, new SoftReference<>(ext));
                }
                return ext;
            }
        }
        return null;
    }

    /** The persistent local overlay only; never consults caches or external IO. */
    public ConstantInfo lookupLocal(Name name) {
        return (ConstantInfo) locals.valAt(name);
    }

    /**
     * Identity of the actual external declaration view, including admission
     * visibility. Descriptive extensions copied onto another Env do not establish
     * this relation. Local overlays intentionally do not affect it.
     */
    public boolean sameExternalView(Env other) {
        return other != null && externalLookup == other.externalLookup
            && visibilityCheck == other.visibilityCheck;
    }

    public ConstantInfo lookupOrThrow(Name name) {
        ConstantInfo ci = lookup(name);
        if (ci == null) {
            throw new RuntimeException("Unknown constant: " + name);
        }
        return ci;
    }

    /**
     * Add a constant, rejecting duplicates as in Lean src/kernel/environment.cpp check_name.
     * Returns a NEW Env with the constant added.
     * The original Env is unchanged (persistent/immutable).
     */
    public Env addConstant(ConstantInfo ci) {
        if (lookup(ci.name) != null) {
            throw new RuntimeException("Constant already declared: " + ci.name);
        }
        return new Env(locals.assoc(ci.name, ci), sharedCache,
                      quotEnabled, externalLookup, externalSize, visibilityCheck, extensions,
                      primitiveBootstrap, trustedPrimitiveBindings, canonicalPrimitives);
    }

    /** Returns a NEW Env with quot enabled. */
    public Env enableQuot() {
        if (quotEnabled) return this;
        return new Env(locals, sharedCache, true, externalLookup, externalSize, visibilityCheck, extensions,
                       primitiveBootstrap, trustedPrimitiveBindings, canonicalPrimitives);
    }

    /**
     * Environment extension access (Lean 4's getState/modifyState). withExtension returns a NEW Env
     * with extension {@code key} set to {@code val} (the env is immutable; the extension branches
     * with it). getExtension reads the current state (null if unset). Keys are interned keywords.
     */
    public Env withExtension(Object key, Object val) {
        return new Env(locals, sharedCache, quotEnabled, externalLookup, externalSize,
                       visibilityCheck, extensions.assoc(key, val),
                       primitiveBootstrap, trustedPrimitiveBindings, canonicalPrimitives);
    }

    /** The whole extension map (identity tells whether a step changed any extension). */
    public clojure.lang.IPersistentMap extensions() {
        return extensions;
    }

    public Object getExtension(Object key) {
        return extensions.valAt(key);
    }

    public Object getExtension(Object key, Object notFound) {
        return extensions.valAt(key, notFound);
    }

    /**
     * Whether the quotient module is initialized (Lean's is_quot_initialized): the flag set when
     * the package is admitted or loaded, and the four primitives add_quot generates actually
     * present (and, in a staged view, admitted). Memoized when the view is stable; a staged
     * view's visibility moves with the verifier (forward and back), so it is asked each time.
     */
    public boolean isQuotEnabled() {
        if (!quotEnabled) return false;
        if (visibilityCheck != null) return TypeChecker.hasQuotPackage(this);
        byte r = quotPackage;
        if (r == 0) quotPackage = r = TypeChecker.hasQuotPackage(this) ? (byte) 1 : (byte) 2;
        return r == 1;
    }

    /**
     * Whether this is a staged view: its external declarations become visible as the verifier
     * admits them, so what a lookup returns can change on this same Env object.
     */
    public boolean isStaged() {
        return visibilityCheck != null;
    }

    /** Whether `other` has this env's local overlay itself (no constant added, removed or replaced). */
    public boolean sameLocals(Env other) {
        return other != null && locals == other.locals;
    }

    /** The number of constants added to this env itself (its session overlay), not counting
     *  those reachable only through the external lookup. */
    public int localCount() {
        return locals.count();
    }

    public int size() {
        if (externalLookup != null) {
            return Math.max(locals.count(), externalSize);
        }
        return locals.count();
    }

    /**
     * Return the per-context local constants (the session overlay).
     * Declarations reachable only through externalLookup (e.g. a PSS
     * store) are NOT included; for non-PSS envs, where every addition
     * lands in locals, this is all declarations.
     */
    public java.util.Collection<ConstantInfo> allConstants() {
        java.util.ArrayList<ConstantInfo> result = new java.util.ArrayList<>();
        // Add all locals
        for (Object entry : locals) {
            clojure.lang.MapEntry me = (clojure.lang.MapEntry) entry;
            result.add((ConstantInfo) me.val());
        }
        return result;
    }

    /**
     * Fork is a no-op for immutable Env — the persistent map is already shared.
     * Returns a new Env with the same locals (via structural sharing) and
     * the same shared cache. Additions to the fork don't affect the original.
     */
    public Env fork() {
        // Already immutable — just return this.
        // The caller can addConstant() which returns a new Env.
        return this;
    }

    private static boolean truthy(Object value) {
        return value != null && !Boolean.FALSE.equals(value);
    }
}
