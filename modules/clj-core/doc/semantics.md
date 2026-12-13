# How does a Clojure expression get its value?

Consider an expression whose unused branch would throw.

```clojure
(let [x nil]
  (if x (throw nil) true))
```

**Small-step** asks what the program does next. **Big-step** asks which evaluations
justify its result. A trace shows when the branch disappears. A derivation shows
why there is no obligation to evaluate that branch.

| What exists in this draft? | What can we conclude? |
|---|---|
| [CljCore's small-step evaluator](../resources/ansatz/clj_core/eval.edn) | We can run translated programs. The kernel checks the two budget claims for this example below. |
| [A separate miniature language](../test/ansatz/clj_core_s5_spike.edn) | Its big-step derivations imply small-step runs. This tests a proof technique. |
| [Selected lemmas about CljCore](../test/ansatz/clj_core_s5_real_probe.edn) | We have proofs about values, substitution for `let`, and particular steps inside `let` and a binding frame. |
| **Proposed** for CljCore | A complete big-step relation, a runnable evaluator for it, and a proof in both directions that it agrees with small-step. |

The figures here are hand-written. They cover a fragment of the **translated core**.
We use source names for readability. The machine represents local occurrences by
the number of binders between the occurrence and its binder. Macro expansion and
name resolution happen before these rules apply.

## 1. Following a program one step at a time

For now expressions neither read nor change the store, so we omit it. Write
$e \longrightarrow e'$ for one reduction. A value $v$ needs no further reduction.
Write $b[v/x]$ for substitution of $v$ for free occurrences of $x$ in $b$,
respecting shadowing. Let $T(v)$ be false exactly for `nil` and `false`.

$$
\frac{}{\mathsf{let}\ x=v\ \mathsf{in}\ b \longrightarrow b[v/x]}
\quad\text{Let}
$$

$$
\frac{T(v)}{\mathsf{if}\ v\ p\ q \longrightarrow p}
\quad\text{If-True}
\qquad
\frac{\neg T(v)}{\mathsf{if}\ v\ p\ q \longrightarrow q}
\quad\text{If-False}
$$

What if the initializer or test still needs work? The hole $\square$ marks
the next place to evaluate. Neither branch contains the hole.

$$
E ::= \square \mid \mathsf{let}\ x=E\ \mathsf{in}\ b \mid \mathsf{if}\ E\ p\ q
\qquad
\frac{e \longrightarrow e'}{E[e] \longrightarrow E[e']}
\quad\text{Context}
$$

This context rule is for the pure fragment above. A dynamic binding can change
the meaning of a read, as §3 illustrates.

```clojure
    (let [x nil] (if x (throw nil) true))
→   (if nil (throw nil) true)               ; substitute nil for x
→   true                                    ; select the else branch
```

Two reductions reach `true`. The runner spends one more unit of budget to
observe that it has halted. The kernel checks `example_two` (budget 2 runs out)
and `example_three` (budget 3 returns `true`) for the core term, for every
host profile, oracle and initial store. These checks start after translation.

## 2. Justifying the result in one derivation

**Proposed big-step rules.** Read $e \Downarrow v$ as “$e$ evaluates to $v$”.
Read each rule from the premises above the line to the conclusion below it.

$$
\frac{}{v \Downarrow v}\quad\text{Value}
\qquad
\frac{e \Downarrow v \qquad b[v/x] \Downarrow w}
     {\mathsf{let}\ x=e\ \mathsf{in}\ b \Downarrow w}\quad\text{Let}
$$

$$
\frac{c \Downarrow v \qquad T(v) \qquad p \Downarrow w}
     {\mathsf{if}\ c\ p\ q \Downarrow w}\quad\text{If-True}
$$

$$
\frac{c \Downarrow v \qquad \neg T(v) \qquad q \Downarrow w}
     {\mathsf{if}\ c\ p\ q \Downarrow w}\quad\text{If-False}
$$

Here is the whole derivation. Abbreviate `(throw nil)` by $p$, `nil` by $n$
and `true` by $t$.

$$
\frac{
  \frac{}{n \Downarrow n}
  \qquad
  \frac{\frac{}{n \Downarrow n}\qquad \neg T(n)\qquad \frac{}{t \Downarrow t}}
       {\mathsf{if}\ n\ p\ t \Downarrow t}
}{
  \mathsf{let}\ x=n\ \mathsf{in}\ (\mathsf{if}\ x\ p\ t) \Downarrow t
}
$$

There is no premise for $p$. Replacing it by any other well-formed core
expression leaves the derivation intact. This says nothing about skipping
analysis of an invalid source form.

We can recover the trace length by charging zero for Value and one plus the
sum of premise costs for Let and If. The derivation costs two. The proposed
clocked evaluator also has a recursion limit so that it can always return
control to its caller. That limit and the trace length measure different things.

## 3. Which bindings does a function see?

Assume `*mode*` is a dynamic Var with root `:root`. The function below is
created before the dynamic binding and called twice.

```clojure
(let [x :outer
      f (fn [] [x *mode*])]
  (let [x :inner]
    [(binding [*mode* :local] (f))
     (f)]))
;; => [[:outer :local] [:outer :root]]
```

The outer `let` substitutes `:outer` into the function body. The inner `let`
has no occurrence of `x` left to replace there. The Var reference survives.
Each call reads it under the bindings active **at the call**.

For this read-only fragment let $W$ map Vars to root values and $D$ be a
stack of binding frames, innermost first. Define $L(W,D,g)$ by looking up
$g$ in the first frame that binds it, falling back to $W(g)$. Assume the
root exists and the binding is valid. Initializers are evaluated before entry.
Write $B_F(b)$ for the core binding form with prepared frame $F$ and
$[F]b$ for the active runtime frame.

**Small-step.** The active frame stays around the body until it returns.
$D$ is recovered from the surrounding frames.

$$
\frac{L(W,D,g)=v}{W,D \vdash g \longrightarrow v}
\qquad
\frac{}{W,D \vdash B_F(b) \longrightarrow [F]b}
$$

$$
\frac{W,F::D \vdash b \longrightarrow b'}{W,D \vdash [F]b \longrightarrow [F]b'}
\qquad
\frac{}{W,D \vdash [F]v \longrightarrow v}
$$

**Proposed big-step.** The extended stack appears only in the premise for
the body. The caller resumes with its original stack.

$$
\frac{L(W,D,g)=v}{W,D \vdash g \Downarrow v}
\qquad
\frac{W,F::D \vdash b \Downarrow v}{W,D \vdash B_F(b) \Downarrow v}
$$

For the first call the stack contains `{*mode* :local}`. For the second it
is empty. The same lookup rule explains both. The display combines frame
entry and exit, which cost one reduction each on a normal return.

## 4. What would make the formalization complete?

The target is **every term of CljCore**, including runtime forms that never
appear in Clojure source. This leaves the existing boundary of the modeled
language explicit. A primitive outside the model may yield a reason for
declining a claim. That outcome differs from throwing a Clojure exception.

The full judgment threads state and records costs. In a sequencing rule,
the final state of one premise becomes the initial state of the next.

$$
\frac{\langle s,e\rangle\Downarrow_i\langle s_1,v\rangle
\qquad \langle s_1,b[v/x]\rangle\Downarrow_j\langle s_2,r\rangle}
{\langle s,\mathsf{let}\ x=e\ \mathsf{in}\ b\rangle
 \Downarrow_{i+1+j}\langle s_2,r\rangle}
$$

If the initializer throws, the body never runs. That requires another rule.
If the body assigns to a dynamic Var, the binding frame can change. If it
forces a lazy sequence, later reads can observe a memoized result. The full
relation must specify each of these cases even when a figure omits them.

For a fixed host and oracle, start both semantics from the same well-formed
program at the root. The **proof goal** is that a big-step derivation exists
with cost $k$, result $r$ and final state $s'$ exactly when the machine runs
out of budget at $k$ and returns $r$ with that state at $k+1$. A single
timeout cannot establish divergence. Agreement between the two models also
leaves the separate question of agreement with real Clojure implementations.

The [engineering plan](clj-core-design.md#12-s5-clocked-big-step-and-metatheory--plan)
gives the exact hypotheses and proof obligations. A paper can introduce
one feature at a time as above. For each figure we should name the underlying
rules, record the restrictions and prove any combined rule used in their place.
