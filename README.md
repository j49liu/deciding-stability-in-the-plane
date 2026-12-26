# Deciding stability in the plane

Lean 4 companion to Jun Liu’s manuscript *Deciding stability in the plane*.
The [theorem guide](THEOREMS.md) tracks the paper section by section.
The formalization proves the stability classifications for the explicit
families and the rational two-pole classification. At nonmonodromic
equilibria of finite Noetherian chains and rational polynomials, both
local stability questions are decidable. For convergent Taylor programs
with exact algebraic coefficients, one primitive recursive procedure
predicts both answers. Each answer eventually stabilizes. The predictor
requires neither an isolation promise nor a convergence radius.

The joint analytic result is [`Plane.Uniform.analytic`](uniform/Analytic.lean).
It uses the Lean 4.35 build. The main build alone states local
nonaccumulation as a hypothesis in the predictions. The second build
proves it using the real resolution and passage constructions here
and the upstream finiteness theorem.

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
* [The smooth input algorithms](Plane/ApproxGrid.lean) compute a finite
  rational table for any mixed derivative on a compact box. The proofs
  cover [inversion](Plane/ApproxDamp.lean), [the cutoff](Plane/ApproxCutoff.lean),
  [interpolation](Plane/ApproxInterpolation.lean) and
  [the focus family](Plane/ApproxFocus.lean).
* [Real reduction](Plane/FoliateEffective.lean) searches for a depth
  bound for point blow-ups from algebraic Taylor programs. The
  [termination proof](Plane/FoliateReduce.lean) uses axis contacts and
  a real growth inequality. [Resolution of zeros](Plane/ResolveArms.lean)
  also treats convergent pairs with nonisolated zeros.
* [The characteristic tests](Plane/FoliateCharacteristic.lean) decide
  whether an isolated zero admits an incoming or outgoing characteristic
  arc. No convergence radius is required. [The stability decisions](Plane/FoliateStability.lean)
  cover local attraction, global attraction and isolated nonmonodromic zeros.
* [The Noetherian compiler](Plane/ChainCompiler.lean) gives those decisions
  directly from polynomial differential equations and algebraic initial
  values. The identity tests cover [ordinary expressions](Plane/ChainIdentity.lean)
  and [restrictions to implicit graphs](Plane/BranchIdentity.lean).
  [The isolation decision](Plane/MarkDecision.lean) searches for a
  certificate of isolation or a curve of common zeros. [The LAS
  decision](Plane/MarkAttraction.lean) covers every nonmonodromic input.
* [The characteristic algorithm for finite chains](Plane/ShearDecision.lean)
  follows the zero set and the vector field in parallel. After
  [straightening a graph](Plane/ShearArc.lean), the signed sector
  search applies to both sides. The [polynomial specialization](Plane/ShearPolynomialTests.lean)
  covers arbitrary rational degrees and supplies the last local test for
  the fixed-degree revision bound.
* [Analytic division](Plane/DivideFactor.lean) removes a scalar factor
  from any nonzero analytic planar field germ. The residual field
  has no other zero nearby. [The sector lemma](Plane/SectorLemma.lean)
  constructs the complementary sectors and characterizes instability
  by an orbit in a sector or on an invariant boundary. [An example](Plane/SectorExample.lean)
  shows why boundary orbits matter. [The test in the original field](Plane/SectorField.lean)
  uses outgoing characteristics and a tangency and radial sign condition
  on accumulating equilibria. [The boundary algorithm](Plane/ArmDecision.lean)
  decides the sign and tangency condition by reducing it to a finite
  [query on the zero set](Plane/ArmQuery.lean).
* [The Taylor program tests](Plane/TaylorStability.lean) compute both
  characteristic predicates and the boundary obstruction with one
  halting oracle. [The finite certificate argument](Plane/TaylorJump.lean)
  turns the two complementary searches into one convergent prediction.
* [The revision lower bound](Plane/Changes.lean) gives Taylor programs for
  polynomial fields whose stability admits convergent computable
  predictions with no computable bound on the number of revisions.
* [The focal computation](Plane/FocalFinite.lean) decides the center,
  LS and LAS questions at each fixed degree with linear part J.
  [Exact algebraic arithmetic](Plane/FocalAlgebraic.lean) implements
  the coefficient tests.
* [The isolation test](Plane/GermIsolation.lean) semidecides isolation
  of an analytic zero from exact algebraic Taylor coefficients alone.
* [The first-return search](Plane/GermClassification.lean) starts from
  local Taylor data. On the monodromic promise it finds the section,
  semidecides failure of the center condition, and relates stability
  to asymptotic stability under time reversal.
* [The polynomial applications](uniform/Applications.lean) bound the
  number of revisions at fixed degree for LS and LAS at isolated zeros.
  The joint bound covers every table. One predictor works
  across all degrees on polynomial germs given by Taylor coefficients
  alone, including at nonisolated equilibria.
* [The cycle search](Plane/ProbeUpper.lean) obtains the hyperbolic-cycle
  bounds from rational evaluations and bounds on compact boxes.
* [The two-pole proof](Plane/PoleRays.lean) gives the geometric
  alternative and the entry test for maximal polynomial flows.
  [The rational implementation](Plane/PoleDecision.lean) decides class
  membership and decides GAS under the promise of no periodic orbit.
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

## Analytic and polynomial dependencies

The project includes adaptations of the analytic local flow,
Weierstrass preparation, and polynomial orbit definitions from
[Alex Gerko’s proof](https://github.com/agerko1729/hilbert-16-uniform/tree/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2).
Each adapted module names its source. The
[license](docs/Gerko-LICENSE.txt) and
[FourCycles notice](docs/FourCycles-LICENSE.txt) are included.

The main build uses the statement `Hilbert16.ODE.Uniform` in
[the polynomial proofs](Plane/GerkoConsequences.lean). To check those
applications against the proof of this statement, run the second build
after the setup above.

```sh
python3 verify_uniform.py
```

[The script](verify_uniform.py) stages the pinned upstream sources in
`.lake/uniform` and uses their Lean 4.35.0 toolchain and Mathlib revision.
It recompiles the required companion modules, imports the upstream orbit
definitions and analytic flow directly, and adapts one SingleFold proof
to the updated Mathlib characterization of finite generation. It runs
the upstream audit, which checks the exact statement and all upstream
declarations, then checks [Applications.lean](uniform/Applications.lean)
and the imported companion and SingleFold declarations. Both audits
inspect private proof bodies. The staging directory excludes the upstream
comparison challenge.

The second build is substantial. It compiles over 3,000 upstream modules.
With an existing Git checkout containing the pinned revision, pass
`--source /path/to/hilbert-16-uniform`. Use `--cached` to skip the Mathlib
cache download if the staging project already has its dependencies.
[Analytic.lean](uniform/Analytic.lean) proves local nonaccumulation
at arbitrary analytic monodromic equilibria and closes the two
prediction theorems. [CircuitReturn](Plane/CircuitReturn.lean)
constructs the comparison around the singularity.
[Endpoints](uniform/Endpoints.lean) supplies the two scalar models,
[Links](uniform/Links.lean) composes and reverses their passages, and
[Laws](uniform/Laws.lean) verifies the hypotheses needed for the
comparison. The last audit imports the application modules themselves
and checks all their declarations, including private auxiliaries.
