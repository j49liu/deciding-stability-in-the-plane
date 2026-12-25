# Deciding stability in the plane

Lean 4 companion to Jun Liu’s manuscript *Deciding stability in the plane*.
This is a partial formalization. The [theorem guide](THEOREMS.md) distinguishes
the results proved for explicit vector fields from implications that require
geometric or algorithmic input. It also records differences from the manuscript.

## Where to start

* [The escape construction](Plane/ScoreFamily.lean) produces an entire
  integer-and-sine family. Each designated disk lies entirely in the basin
  or consists entirely of escaping points. Global asymptotic stability
  is Π⁰₂-complete on the family.
* [Inversion](Plane/PoleGevrey.lean) gives globally Lipschitz fields
  in every Gevrey class of order greater than one. Every trajectory tends
  to zero. Deciding Lyapunov stability is still Π⁰₂-complete.
* [Inverse-square interpolation](Plane/PunctureField.lean) gives
  Π⁰₃-complete Lyapunov stability and Σ⁰₃-complete local asymptotic
  stability. The two families have the same Taylor series at zero.
* [The prediction theorem](Plane/Changes.lean) gives Taylor programs for
  polynomial fields whose stability admits convergent computable
  predictions with no computable bound on the number of revisions.
* [The oscillator](Plane/OscResults.lean) realizes Π⁰₂-complete global
  asymptotic stability with negative divergence and prescribed common
  finite Taylor data.

The [definitions for integral curves](Plane/Orbit.lean) and
[partial flows](Plane/FlowDefs.lean) include the required existence
conditions. [The index definitions](Plane/Index.lean) use computable
many-one reductions. A classification of a parameter set concerns the
specified family. A uniform algorithm for a broader input language needs
a separate proof.

## Build and audit

Install Git, Python 3 and [Elan](https://github.com/leanprover/elan).
Run these commands in the repository root.

```sh
./fetch-proofs.sh
lake exe cache get
python3 verify.py
```

The toolchain file selects Lean 4.34.1. Lake pins Mathlib and its dependencies.
The first command checks out the
[SingleFold sources](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/SingleFold)
at the indicated revision. These are Lean sources compiled against the
project’s Mathlib. The escape proof uses the existence of witnesses. The
crossing proof uses uniqueness as well. The Scalar and Rates directories
contain the required modules from the two real-line companion projects.

[verify.py](verify.py) builds [Plane.lean](Plane.lean), runs
[Audit.lean](Audit.lean), and checks that every local module is included.
The audit traverses the axiom dependencies of local declarations, including
private lemmas. It allows only `propext`, `Classical.choice`, and `Quot.sound`.
After setup, `lake build Plane` runs the build alone. To inspect a statement
and its hypotheses, open a Lean file in the project and use, for example,

```lean
import Plane

#check Plane.Escape.escape_theorem
#print Plane.Escape.EscapeFamily
#print Plane.Escape.Attractive
#check Plane.Pole.inversion_full
#check Plane.Escape.Attractive.complexity
```

Lean checks the stated implications. The audit cannot establish that a
hypothesis is available for a particular input language or that a formal
statement captures every clause of a paper theorem.
