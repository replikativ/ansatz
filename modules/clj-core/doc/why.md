# Why CljCore exists

## Clojure has no standard

Most languages with several implementations have a document that says what a program means:
Scheme has its reports, JavaScript has ECMAScript, C has its ISO standard. Clojure does not.
What a Clojure program does is whatever the reference implementation on the JVM does, and the
other implementations (ClojureScript, babashka, nbb, and newer ones) follow it as closely as
their platforms allow.

That works well most of the time, and for good reasons: Clojure's core is small and stable.
But it leaves questions that are hard to answer:

- Does my code mean the same thing in ClojureScript as on the JVM?
- I am writing a Clojure interpreter, compiler or tool. Which behaviours must I match, which
  are accidents of one implementation, and which are deliberately left open?
- What exactly does `(first (map f xs))` do: how often is `f` called, and when?

You can answer each of these by trying it out, on each implementation, in each version. CljCore
is the result of doing that systematically and writing down the answers in a form a computer
can run and check.

## Step 1: measure what the implementations do

We started without any theory. We collected about 4,000 small Clojure programs, each testing
one thing: an edge case of `nth`, the order of a map's keys, how many elements a lazy sequence
realizes, what `try` catches. About a thousand are written by hand; the rest are generated from
tables of `clojure.core` functions and argument shapes. We ran every program on five
implementations, twice each:

| Profile | Implementation |
|---|---|
| `:jvm112` | Clojure 1.12 on the JVM |
| `:jvm113` | Clojure 1.13 (alpha) on the JVM |
| `:bb` | babashka |
| `:js` | ClojureScript on Node.js |
| `:nbb` | nbb |

Most programs give the same result everywhere. Where they do not, we wrote the difference down,
with the programs that show it. That list is [the quirks register](../../../tools/clj-hosts/QUIRKS.md).
Some differences are platform choices (JavaScript has one number type), some follow from how an
implementation is built (an interpreter accepts code a compiler rejects), a few look like
bugs.

## Step 2: write down the meaning, and check it

Then we wrote CljCore: an interpreter for core Clojure that is written as a precise definition.
For every form it says what happens, step by step, and where an implementation makes its own
choice, it consults that implementation's *profile*: chunk sizes of lazy sequences, which
numbers exist, which calls throw, how many entries a map keeps in insertion order.

Every change to CljCore runs all 4,000 programs through it, for each of the five profiles, and
compares its answers with what the real implementation did. A single wrong answer fails the
build.

## The rule: never guess

The most important decision was this: CljCore must never give a wrong answer. When it is not
sure, it does not answer, and it says why. There are three reasons it may not answer:

- **The implementations leave it open.** The order in which a hash set iterates, or the number
  `hash` returns, are not part of the language: they differ between implementations and
  versions. CljCore says "no claim" here on purpose, and it will stay that way.
- **CljCore does not cover it yet.** Metadata and sorted collections, for example. These are
  gaps, and each carries a reason you can look up.
- **The form is outside the part of Clojure CljCore describes**, such as Java or JavaScript
  interop, records and protocols, or reader tricks. CljCore says "outside" for these.

This is what makes the answers useful: when CljCore says a form returns 5 on babashka, that is
what babashka does.

## Laziness

Lazy sequences were the hardest part, and the place where implementations differ most in ways
that matter. When is a lazy sequence realized? How many elements does `map` compute when you
take one? (Often 32: sequences over vectors and ranges are realized in chunks of 32.) What
happens when realizing an element throws, and you try again? CljCore models lazy sequences the
way the implementations build them, chunks included, so it can answer these questions per
implementation, and it says "no claim" where they behave unpredictably (for example, retrying
a lazy sequence whose computation threw).

## What it is good for

- **Knowing how far the implementations agree,** and where they do not: the
  [conformance report](conformance.md), regenerated from the test results.
- **Knowing what your code does on each implementation** before you ship it there.
- **Testing a Clojure implementation or tool.** The 4,000 programs and CljCore's answers form a
  test suite for anything that runs Clojure: you can see which behaviours you match and which
  you differ on, and the report can include your implementation.
- **Learning Clojure's precise behaviour,** including the corners: laziness, evaluation order,
  dynamic binding, what is guaranteed and what is not.
- **Proving things about Clojure code.** CljCore is defined in Ansatz, a proof assistant. Today
  you can prove properties of plain Clojure functions through Ansatz's model of `clojure.core`;
  connecting those proofs to CljCore's five implementations is the next step. See
  [Proving things about Clojure code](proving.md).

Next: [Getting started](getting-started.md).
