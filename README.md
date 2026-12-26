# Deciding stability in the plane

Lean 4 formalization of Jun Liu’s paper *Deciding stability in the plane*,
[Hexagon 2612.08232v1](https://hexagonmath.org/abs/2612.08232) (December 2026).
[Read the paper (PDF)](paper/deciding-stability-in-the-plane-2612.08232v1.pdf).

The [theorem guide](THEOREMS.md) links the paper’s results to their
Lean statements and explains where the proofs differ. The paper cites
[revision `2de451d`](https://github.com/j49liu/deciding-stability-in-the-plane/tree/2de451deea97ce641a7a49fcf8694a4bf4d680bb).

For smooth inputs in every fixed dimension of at least two, the
[three classifications](Plane/CubeIndexResult.lean) give Π⁰₃-completeness
for Lyapunov stability, Σ⁰₃-completeness for local asymptotic stability
and Π⁰₂-completeness for global asymptotic stability. The
[restricted classes](Plane/CubeIndexPromises.lean) retain these bounds.
For global stability the proofs also cover [integer-and-sine formulas](Plane/CubeSine.lean)
and [exact Taylor programs with tail bounds](Plane/CubeTaylorUpper.lean).

In the plane, both local questions are decidable at nonmonodromic
equilibria of finite Noetherian chains and rational polynomials.
For convergent Taylor programs with exact algebraic coefficients,
one primitive recursive procedure predicts both answers. Each answer
eventually stabilizes. The predictor requires neither an isolation
promise nor a convergence radius.

The two builds below work together. Lean 4.34 checks the companion,
including the predictions conditional on local nonaccumulation.
Lean 4.35 checks the upstream proof, proves nonaccumulation and
discharges the hypotheses. The combined statements include
[`Uniform.analytic`](uniform/Analytic.lean) for analytic germs,
[`Uniform.taylor_degrees`](uniform/TaylorDegrees.lean) for the five
classifications on one rational Taylor decoder and
[`Uniform.nested_all`](uniform/Revision.lean) for the revision bound
on all fixed-degree polynomial tables.

## Where to start

* [The escape construction](Plane/ScoreFamily.lean) produces an entire
  integer-and-sine family. Each designated disk lies entirely in the basin
  or consists entirely of escaping points. Global asymptotic stability
  is Π⁰₂-complete on the family.
* [The fixed field](Plane/EuclidResult.lean) realizes c.e.-complete
  basin membership along an integer ray. The proof also computes the
  degrees of Euclidean distance to the basin, its complement and its boundary.
* [Inversion](Plane/PoleGevrey.lean) gives globally Lipschitz fields
  in every Gevrey class of order greater than one. Every trajectory tends
  to zero. Deciding Lyapunov stability is still Π⁰₂-complete.
  [The dilation argument](Plane/ZoomResult.lean) preserves the inward
  estimate with one Lipschitz constant for the whole family.
* [Inverse-square interpolation](Plane/PunctureField.lean) gives
  Π⁰₃-complete Lyapunov stability and Σ⁰₃-complete local asymptotic
  stability. The two families have the same Taylor series at zero.
* [The smooth input algorithms](Plane/ApproxGrid.lean) compute a finite
  rational table for any mixed derivative on a compact box. The proofs
  cover [inversion](Plane/ApproxDamp.lean), [the cutoff](Plane/ApproxCutoff.lean),
  [interpolation](Plane/ApproxInterpolation.lean) and
  [the focus family](Plane/ApproxFocus.lean).
* [Real reduction](Plane/AdaptPlanResult.lean) computes a finite
  certificate of the blow-ups from algebraic Taylor programs.
  [The certificate](Plane/AdaptPlan.lean) records the charts, the
  exceptional directions and the checks on the incident branches.
  [Resolution of zeros](Plane/ResolveArms.lean) also treats
  convergent pairs with nonisolated zeros.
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
* [The local reductions](Plane/LocalQueryChain.lean) reduce each
  stability question to one query about the other on finite chains.
  With linear part J, [the focal computation](Plane/ReflectResult.lean)
  semidecides instability and local asymptotic stability from Taylor
  coefficients alone. [The center reductions](Plane/ReflectFinite.lean)
  work on chain codes and rational polynomials. At each fixed degree
  [the finite cutoff](Plane/FocalFinite.lean) gives decisions for all three.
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
  alone, including at nonisolated equilibria. [The nesting proof](Plane/Nested.lean)
  bounds revisions by counting only cycles with a change of return sign.
* [The cycle search](Plane/ProbeUpper.lean) obtains the hyperbolic-cycle
  bounds from rational evaluations and bounds on compact boxes.
  [The circle construction](Plane/CrossDataResults.lean) and
  [the joint family](Plane/JointDataResult.lean) supply the effective
  fields for the lower bounds.
* [The two-pole proof](Plane/PoleRays.lean) gives the geometric
  alternative and the entry test for maximal polynomial flows.
  [The rational implementation](Plane/PoleDecision.lean) decides class
  membership and decides GAS under the promise of no periodic orbit.
  [The return test](Plane/PoleProbe.lean) enumerates certificates
  against GAS for polynomial inputs of arbitrary degree.
* [The sphere decision](Plane/Sphere.lean) uses analytic germs at two
  prescribed poles of a smooth flow with no periodic orbit. A flat
  north pole admits a [different classification](THEOREMS.md#sections-9-and-10).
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
