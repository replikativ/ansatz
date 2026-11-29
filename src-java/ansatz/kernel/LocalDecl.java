package ansatz.kernel;

final class LocalDecl {
    final long id;
    final Name name;     // Lean's LocalDecl.userName
    final Expr type;
    final Object binderInfo;
    final Expr fvar;

    LocalDecl(long id, Object name, Expr type, Object binderInfo) {
        this.id = id;
        this.name = Expr.binderName(name);
        this.type = type;
        this.binderInfo = binderInfo;
        this.fvar = Expr.fvar(id);
    }
}
