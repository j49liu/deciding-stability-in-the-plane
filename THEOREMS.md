# What Lean verifies

The numbering follows the 49-page manuscript *Deciding stability in the plane*
at revision `8f4795a`. All declaration names below have the prefix `Plane.`.
The [audit](Audit.lean) lists entry points. The statements and definitions in
the linked files specify all quantifiers and hypotheses.

## Reading the results

* **LS** means Lyapunov stability. **LAS** and **GAS** add local and global
  attraction, respectively. [Orbit](Plane/Orbit.lean) defines these notions
  using integral curves on the forward half-line. [FlowDefs](Plane/FlowDefs.lean)
  gives the equivalent language for partial flows. The open domain of the flow
  records existence. [OscMaximal](Plane/OscMaximal.lean) constructs the local
  evolution from the ODE and proves the correspondence. [OscInversion](Plane/OscInversion.lean)
  constructs complete models in both directions under a global Lipschitz bound.
* [Index](Plane/Index.lean) defines `Complete` using many-one reductions.
  [Cofinite](Plane/Cofinite.lean) and [Omission](Plane/Omission.lean) give the
  third-level and single-omission reductions. `Index.Both` pairs totality
  with finiteness. The difference class in `Index.both_complete` consists of
  differences of two Σ⁰₂ sets.
* The explicit lower bounds use families indexed by natural numbers. Lean
  checks the corresponding predicates on those indices. It also checks
  specific program representations, including the sine syntax and rational
  Taylor coefficient and tail queries. The project does not implement a
  general compiler from every field description in the paper to validated
  flow computations.

## Sections 2 through 5

**Theorem 2.1.** [Flow](Plane/Flow.lean) proves the compact tests
`Evolution.ls_iff`, `las_iff` and `gas_iff`. [Upper](Plane/Upper.lean)
uses them to derive the Π⁰₃, Σ⁰₃ and Π⁰₂ bounds for LS, LAS and GAS.
The `Observations` structure requires enumerable strict violations and
finite-time entry tests with their correctness on valid inputs. Constructing
these enumerators from general effective field names remains open in Lean.

**Theorem 3.1 and Lemmas 3.2–3.4.** [ScoreFamily](Plane/ScoreFamily.lean)
proves `Escape.escape_theorem`. Inspect `Escape.EscapeFamily` for the joint
statement. It includes the primitive recursive syntax, entire extension,
two-sided global solutions, unique zero, derivative −10I, exclusion of
nonconstant periodic solutions, convergence or escape, the basin strip,
uniform test disks, and Π⁰₂-completeness of GAS. The construction uses
[band scores](Plane/Score.lean) and [integer heights](Plane/ScoreHeights.lean).
The sup norm on the two real coordinates gives test squares containing
the Euclidean test disks of the same radius.

**Proposition 3.5 and Theorem 3.6.** [ScoreBasin](Plane/ScoreBasin.lean)
proves hardness on the full integer ray, c.e.-completeness on the designated
sequence of heights, and equivalence to reaching a fixed small target.
[ScoreDistance](Plane/ScoreDistance.lean) gives quantitative separation and
finite-query recovery of the halting predicate from distances to the basin,
its complement, and its frontier. These are lower bounds. The general
monotonicity and degree bound of Proposition 3.5, the c.e. upper bound on
the full ray, and the distance oracle upper bounds remain unverified.

**Theorem 4.1 and Lemmas 4.2–4.3.** [PoleGevrey](Plane/PoleGevrey.lean)
proves `Pole.inversion_full` for the speed exp(1 − exp(‖z‖²)).
[Attractive](Plane/Attractive.lean) states the simultaneous properties and
proves `Escape.Attractive.complexity`. [Clock](Plane/Clock.lean) proves that
the change of time is unbounded. [Inversion](Plane/Inversion.lean) proves
global attraction and the open set of homoclinic points on negative
instances. The unit disk is invariant and absorbing. [Gaussian](Plane/Gaussian.lean)
proves flatness by differentiating in inverted coordinates.
[Tame](Plane/Tame.lean), [Cauchy](Plane/Cauchy.lean) and
[CauchyCover](Plane/CauchyCover.lean) supply the analytic estimates and the
passage to every compact set. The bounds apply to these formulas. The
general claim about extracting all constants algorithmically in Lemma 4.2
is not formalized.

**Theorem 5.1.** The elementary angular cutoff has a conditional proof in
[ReturnCutoff](Plane/ReturnCutoff.lean) and
[ReturnCompleteness](Plane/ReturnCompleteness.lean). The score and the
one-turn sign and fixed-point arguments are proved. The reductions assume
a return section and solutions of the indicated polar equation realizing it.
The full construction and regularity proof for this specific elementary
cutoff remain to be formalized.

**Lemma 5.2 and Corollary 5.3.** [JetProgram](Plane/JetProgram.lean)
proves the exact coefficient and tail properties of the entire function
and the profiles. The series uses factorial weights. [ReturnDouble](Plane/ReturnDouble.lean)
proves the multiplicities. [PunctureField](Plane/PunctureField.lean)
proves `Puncture.smooth_family` for the inverse squared radius used in
the paper. It gives Π⁰₃-complete LS and Σ⁰₃-complete LAS on actual integral
curves. The companion lemmas cover completeness, analyticity off zero,
and equality of all jets with the rotation field. [PunctureOrbit](Plane/PunctureOrbit.lean)
and [PunctureReturn](Plane/PunctureReturn.lean) prove monotonicity, the circle
criterion and the quadratic leading term of the time-2π displacement.
[PunctureGevrey](Plane/PunctureGevrey.lean) proves the planar Gevrey
estimates for both signs. [Smooth](Plane/Smooth.lean) retains the
inverse-fourth-power variant.

## Sections 6 through 8 and Appendix A

These sections contain the largest gaps. In particular, an application
of the conditional local results to a rational polynomial input needs a
proof that the required data can be computed from its coefficients.

**Theorems 6.2 and 6.8 and Lemmas 6.3–6.7.** [FlowLocal](Plane/FlowLocal.lean)
and [FlowDirections](Plane/FlowDirections.lean) give the homoclinic
obstruction, a limiting-direction test from ray crossings, and the
criterion `Reverses.ls_iff_no_outgoing`. The hypotheses include ordered
sections and a ray condition on the relevant orbits. [ReturnStrip](Plane/ReturnStrip.lean)
proves the necessary sign in a singular departure test. The effective
resolution algorithm, the full departure criterion, the Jordan curve and
first backward crossing arguments, and their assembly into the decision
procedure are missing. Example 6.9 has no corresponding proof yet.

**Theorem 7.1 and Lemmas 7.2–7.3.** [ReturnSector](Plane/ReturnSector.lean)
proves the leaf-sign and strip estimates. [ReturnIndicial](Plane/ReturnIndicial.lean)
and [ReturnImplicit](Plane/ReturnImplicit.lean) prove the indicial
polynomial and the finite identity test under the graph hypotheses.
[Isolation](Plane/Isolation.lean) proves c.e.-completeness of isolation
on one family of polynomial Taylor programs. A general isolation
semidecision, construction of analytic arms, and the nonisolated
stability algorithms are missing.

**Theorem 8.1, Lemmas 8.2–8.3 and Corollary 8.4.**
[ReturnFlow](Plane/ReturnFlow.lean) transfers the one-dimensional return
criteria to a flow satisfying `Return.Section`. [ReturnCases](Plane/ReturnCases.lean)
and [ReturnSigns](Plane/ReturnSigns.lean) treat identity, strict displacement
and isolated zeros. [ReturnPredict](Plane/ReturnPredict.lean) gives a
computable predictor from enumerable signs and the stated section and
nonaccumulation data. [ReturnCycles](Plane/ReturnCycles.lean) relates
isolated fixed points to distinct periodic orbits.
[ReturnHilbert](Plane/ReturnHilbert.lean) proves that the pair of answers
changes at most once plus the number of limit cycles under the hypotheses
of `Return.Predictor.bounded_predictions`. A degree-dependent bound can be
substituted if available. This does not establish such a bound.
The general first-return interval construction, effective characteristic
tests, and the nonaccumulation argument of Proposition A.1 remain missing.

**Proposition 8.6.** [ReturnRotation](Plane/ReturnRotation.lean) derives
the two semidecisions from an analytic displacement and tests for the
first nonzero coefficient. Deriving those tests from the given input
language and completing the center reductions remain open.

## Sections 9 and 10

**Theorem 9.1.** [Taylor](Plane/Taylor.lean) proves co-c.e.-complete LS
and c.e.-complete LAS on the sparse families with linear part J.
[LocalProgram](Plane/LocalProgram.lean) and [Binomial](Plane/Binomial.lean)
give rational coefficient queries and absolute tail bounds for the
homogeneous blocks. The one-circle construction below supplies the
Π⁰₂ lower bound for GAS. The upper bounds for the entire input class
depend on the procedures described in Sections 2 and 8.

**Proposition 9.2.** [Changes](Plane/Changes.lean) proves both
`Horizontal.computable_prediction` and `Horizontal.no_revision_bound`.
The latter quantifies over every correct convergent computable predictor
and every computable bound. [ChangeFamily](Plane/ChangeFamily.lean) and
[HorizontalTail](Plane/HorizontalTail.lean) supply the field and its data.

**Theorem 9.3.** [OneCircle](Plane/OneCircle.lean) proves
Π⁰₂-completeness and the at-most-one-circle property, including the
actual rotating solutions. [Circle](Plane/Circle.lean) proves monotonicity
and the basin inclusion. [Complete](Plane/Complete.lean) proves
two-sided existence. [ExtraCircle](Plane/ExtraCircle.lean) proves
c.e.-completeness of the family with a fixed inner basin radius 1/2
and outer entry radius 2. The optional modification giving a common
computable global Lipschitz constant is absent.

**Theorem 10.1, Lemma 10.2, Corollary 10.3 and Proposition 10.4.**
[FlowChart](Plane/FlowChart.lean) gives the chart formulas and their
analyticity. [FlowSection](Plane/FlowSection.lean) and
[FlowPoles](Plane/FlowPoles.lean) derive the two-pole alternative under
geometric hypotheses. [Orientation](Plane/Orientation.lean) proves the
promised algorithm, the two oracle reductions, and the decomposition of
negative instances from `Orientation.Data`. The data include a computable
class test, reversal, no circuits, ordered sections, and an enumerable
entry test. [FlowAnnulus](Plane/FlowAnnulus.lean) gives the annulus
argument under separation and finiteness hypotheses. The missing steps
include producing these data from rational polynomial syntax and
constructing the general crossing-certificate search. Unrestricted
polynomial GAS remains an open problem in the paper too.

## Section 11 and Appendices B and C

**Lemma B.1.** [CrossFamily](Plane/CrossFamily.lean) proves
`Cross.classified_exists`. Each accepted label corresponds to exactly two
simple crossings, different labels have disjoint pairs, and there are no
unassigned crossings. The same construction gives an entire extension,
syntax and derivative bounds. [CrossCount](Plane/CrossCount.lean) gives a
bijection and the exact cardinality of the set of invariant circles.

**Theorem 11.1.** [CrossComplete](Plane/CrossComplete.lean) proves
`Cross.gas_complete` for the explicit family with zero or two circles.
It also proves that no computable outer bound covers all its circles.
[CrossCircle](Plane/CrossCircle.lean) gives boundedness of the forward
orbits. [CrossHyperbolic](Plane/CrossHyperbolic.lean) computes the
transverse equation and its multiplier. The upper bound for arbitrary
bounded planar fields still depends on the general geometric and
effective steps behind the periodic-orbit search.

**Theorem 11.2 and Appendix C.** `Cross.universal_complete` includes
Π⁰₂-complete LS and Σ⁰₂-complete LAS in the angular family. Its inner
profile uses exp(−1/s⁴) for s equal to squared radius.
[ReturnHyperbolic](Plane/ReturnHyperbolic.lean) proves the angular upper
bounds from a section and enumerable tests. The globally attractive
example of Section 4 supplies the lower bound without small cycles.

[JointStrip](Plane/JointStrip.lean) proves the exterior criterion for the
combined field. [JointInversion](Plane/JointInversion.lean) relates local
asymptotic stability after inversion to the existence of a ball visited
by every original orbit. [JointProduct](Plane/JointProduct.lean) clears a
denominator by multiplying the speed by the strictly positive factor
exp(−4s) + (K(s) − 1)² before inversion. [JointResult](Plane/JointResult.lean)
proves `Joint.joint_with_circles` for the resulting smooth, flat, globally
Lipschitz family. Its LAS predicate is complete for the difference of two
Σ⁰₂ sets. The origin is the sole equilibrium. [JointOrbit](Plane/JointOrbit.lean)
classifies every nonzero return. [JointVariation](Plane/JointVariation.lean)
computes the normal multiplier from the Cartesian variational equation
and constructs a solution with nonzero normal component. The multiplier
is positive and differs from one. The project does not prove a general
equivalence of this variational criterion with differentiability properties
of nonlinear Poincaré maps. The general planar upper bounds in Theorem
11.2 still require the effective geometric inputs.

**Proposition 11.3.** [ReturnFocus](Plane/ReturnFocus.lean) and
[ReturnEvents](Plane/ReturnEvents.lean) prove the strict one-turn comparison
and the outcome for a convergent stream under the score hypotheses and
the indicated section and polar equation. Realizing all such data by the
specified elementary field and establishing all the focus promises are
unfinished.

**Proposition 11.4.** [OscResults](Plane/OscResults.lean) proves
`Oscillator.oscillator_unconditional` for every prescribed common jet order.
The construction includes complete forward and reverse evolutions,
an entire restoring force, negative divergence, exclusion of nonconstant
periodic solutions, and Π⁰₂-completeness and undecidability of GAS. The
local flow construction discharges the flow hypothesis in the earlier
formulation in the same file.

## What a complete verification would still require

Three major items remain. One is validated integration and the
representation of effective names, including the distance upper bounds.
Another is effective desingularization, planar separation, the construction
of sections and the finiteness theorem for analytic passages. The third
is the full realization of the finite-expression cutoff and focus
constructions. A successful run of the audit establishes the formal
claims above subject to their stated hypotheses. It does not close
these gaps.
