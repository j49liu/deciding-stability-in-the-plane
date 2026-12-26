# What Lean verifies

The numbering follows the 50-page manuscript *Deciding stability in the plane*
at revision `f439418`. All declaration names below have the prefix `Plane.`.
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
  Taylor coefficient and tail queries. The uniform upper bounds below use rational approximations and
  local Lipschitz and speed bounds. Each theorem states which operations
  on the original syntax are supplied by the proof.

## Sections 2 through 5

**Theorem 2.1.** [Flow](Plane/Flow.lean) proves the compact tests
`Evolution.ls_iff`, `las_iff` and `gas_iff`. [Upper](Plane/Upper.lean)
uses them to derive the Π⁰₃, Σ⁰₃ and Π⁰₂ bounds for LS, LAS and GAS.
[Euler](Plane/Euler.lean) proves an Euler error estimate, existence up
to the certified time, and the converse estimate on a compact tube.
[MeshCorrect](Plane/MeshCorrect.lean) and [MeshRE](Plane/MeshRE.lean)
construct the three enumerators in `Observations`. They cover partial
flows, including initial points where a later escape may occur.

[NetUpper](Plane/NetUpper.lean) proves `Euler.Net.planar_upper` for locally
Lipschitz fields with an equilibrium at zero. The input routines in
[NetRoutines](Plane/NetRoutines.lean) provide a rational approximation at
each rational point and a speed and Lipschitz bound on each integer box.
These can be partial programs outside the promise. The grid uses the
maximum norm. [NetSineUpper](Plane/NetSineUpper.lean) discharges the
computational hypotheses for every fixed pair of parameterized sine
formulas. The separate Taylor result is described under Theorem 9.1.

[SmoothDataUpper](Plane/SmoothDataUpper.lean) derives these routines
from programs for uniform approximation by rational tables. The
algorithm bounds both components and the four first partial derivatives
on an enlarged box. It evaluates the field by finding a cell that
contains the query point. [CubeUpper](Plane/CubeUpper.lean) and
[CubeDataUpper](Plane/CubeDataUpper.lean) give the same tests on
`Fin n → ℝ` for every fixed n, using the finite nets in
[CubeGrid](Plane/CubeGrid.lean). The data may be partial outside
the valid indices.

[CubeIndexResult](Plane/CubeIndexResult.lean) assembles the upper bounds
and reductions on a common domain of program indices.
`Euler.Cube.Data.smooth_complete` proves all three classifications
for every dimension 2 + n. The upper bounds permit arbitrary dependence
between the coordinates. In [CubeIndexPromises](Plane/CubeIndexPromises.lean),
`local_complete` retains the two local classifications for complete
fields with a unique zero and every local Gevrey bound of order greater
than one. The theorem `global_complete` retains the GAS classification
for complete fields with a unique zero, derivative −10I and no
nonconstant periodic orbit.

**Theorem 3.1 and Lemmas 3.2–3.4.** [ScoreFamily](Plane/ScoreFamily.lean)
proves `Escape.escape_theorem`. Inspect `Escape.EscapeFamily` for the joint
statement. It includes the primitive recursive syntax, entire extension,
two-sided global solutions, unique zero, derivative −10I, exclusion of
nonconstant periodic solutions, convergence or escape, the basin strip,
uniform test disks, and Π⁰₂-completeness of GAS. The construction uses
[band scores](Plane/Score.lean) and [integer heights](Plane/ScoreHeights.lean).
The sup norm on the two real coordinates gives test squares containing
the Euclidean test disks of the same radius.

**Corollary 3.5.** [SineSeries](Plane/SineSeries.lean) gives a uniform
compiler from the planar sine language to exact rational coefficients
and effective absolute tails. The compiler bounds the absolute sum at
twice the requested radius. [PadGlobal](Plane/PadGlobal.lean) proves
`Pad.gas_dimensions`. The same field on the product of the plane
and n extra coordinates admits formula codes, Taylor programs and
mixed derivative tables. [PadFlow](Plane/PadFlow.lean) proves that
every periodic orbit lies in the invariant plane and that the added
coordinates preserve completeness and the derivative −10I.
[PadStability](Plane/PadStability.lean) proves all three equivalences.
[CubeSine](Plane/CubeSine.lean) proves
`Euler.Cube.SineCode.gas_dimensions` on formula codes, both for the
full index set and on the promised class. [CubeTaylorUpper](Plane/CubeTaylorUpper.lean)
proves `Pad.Power.gas_complete` on the domain of valid exact Taylor
programs with absolute tail bounds. Here n counts the extra coordinates.

**Proposition 3.6.** [RayPolynomial](Plane/RayPolynomial.lean) proves
`Ray.c1_ray` and `Ray.polynomial_ray` from tangency to the axes, strict
downward drift, and local asymptotic stability. The horizontal sections
are initial intervals. A degree bound d on the horizontal component gives
at most d + 1 successive monotone intervals on a vertical ray and eventual
constancy. The proof allows finite escape.

**Theorem 3.7.** [EuclidResult](Plane/EuclidResult.lean) proves
`Distance.Euclid.fixed_field`. For one entire field, basin membership
and entry into the Euclidean ball of radius 1/4 are c.e.-complete
on the positive integer heights of the test ray. The same holds on
the designated closed disks. [EuclidCover](Plane/EuclidCover.lean)
checks containment of translated closed disks. [EuclidUpper](Plane/EuclidUpper.lean)
and [EuclidLower](Plane/EuclidLower.lean) give both degree reductions
for the distance to the basin, its complement and its boundary. The
distance algorithms include error estimates for real arguments.
[DistanceResult](Plane/DistanceResult.lean) gives a parallel result
in the maximum norm.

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
passage to every compact set. [Majorant](Plane/Majorant.lean) makes the
exponent in the analytic estimates uniform over every parameter, radius
and evaluation point. [ApproxDamp](Plane/ApproxDamp.lean) proves
`Approx.pole_uniform` for both Cartesian components. For Lemma 4.2,
[RadiusEffective](Plane/RadiusEffective.lean) gives one explicit radius
for all subexpressions. Suppose the constants, coordinates and reciprocals
are bounded by C Uᵈ, where C is a natural number and U ≥ 1. For depth n
put k = (d+1)4ⁿ and u = (C+2)U. On the ball of radius 1/uᵏ⁺² the variation
is at most 1/4 and the derivative norm is bounded by u²ᵏ⁺⁶. The integer
parameters are primitive recursive in C, d and n.

**Remark 4.4.** [ZoomResult](Plane/ZoomResult.lean) proves
`Escape.Zoom.uniform_inversion`. A single Lipschitz constant works
for the whole family, and the inward coefficient is exp(1 − exp(1)).
The formal proof dilates the coordinates before the change of time.
[ZoomRaw](Plane/ZoomRaw.lean) treats the parameter as a real variable.
It bounds the second derivative by a polynomial in the parameter
and the distance from zero. At zero the derivative is always −10I.
With k = (1 + e)ᵈ, the derivative of k Fₑ(z/k) thus has a polynomial
bound in ‖z‖ independent of e, for a sufficiently large fixed d.
[ZoomLipschitz](Plane/ZoomLipschitz.lean) proves the uniform estimate
after damping. [ZoomDisk](Plane/ZoomDisk.lean) compensates for the
auxiliary trigonometric factor by multiplying the clock by 2ᴹ.
[ZoomDynamics](Plane/ZoomDynamics.lean) proves the same stability and
attraction statements. [ZoomData](Plane/ZoomData.lean) gives Gevrey
bounds and effective tables for this family.

**Computing every mixed derivative.** [Approx](Plane/Approx.lean)
uses a word of coordinate directions. [ApproxMVT](Plane/ApproxMVT.lean)
applies the mean value theorem to an entire translated difference.
[ApproxCompile](Plane/ApproxCompile.lean) converts certified rational
samples and primitive recursive derivative bounds into a pointwise
algorithm with explicit error. [ApproxGrid](Plane/ApproxGrid.lean)
computes a finite table covering the requested closed cube. Every point
is inside some grid cell, and every cell containing the point supplies
a valid approximation. Integer cubes suffice for all rational boxes.

[ApproxTube](Plane/ApproxTube.lean) and [ApproxCauchy](Plane/ApproxCauchy.lean)
bound derivatives by controlling the holomorphic extension on shrinking
complex balls. The scale includes the parameter and the cube radius.
The decay estimate absorbs growth in the reciprocal distance to the
singular set. The values on that set are treated separately.

**Theorem 5.1.** [GateResult](Plane/GateResult.lean) proves
`Gate.elementary` for the Cartesian fields with the elementary angular
cutoff. [Patch](Plane/Patch.lean) and [GateSmooth](Plane/GateSmooth.lean)
give a smooth extension across the inactive set with compact Gevrey
bounds at every order above one. Both fields have the full Taylor series
of rotation. [CutoffDynamics](Plane/CutoffDynamics.lean) proves global
existence, the sole equilibrium, monotonicity, the first return, and the
classification of periodic trajectories. At a missing label the quotient
of the displacement by the squared radial offset has a nonzero limit.
[SampleGateChi](Plane/SampleGateChi.lean) encloses the flat cutoff
even when the sign of the argument is unknown. [ApproxAngular](Plane/ApproxAngular.lean)
controls the three damping factors on the active set, and
[ApproxActive](Plane/ApproxActive.lean) proves flatness at every
inactive point. [ApproxCutoff](Plane/ApproxCutoff.lean) proves
`Gate.field_uniform` for both signs.

**Corollary 5.2.** [PadLocal](Plane/PadLocal.lean) proves
`Pad.local_dimensions` for each number of extra coordinates.
[PadGevrey](Plane/PadGevrey.lean) transfers all the Gevrey bounds
to the product. [PadMixed](Plane/PadMixed.lean) computes the effect of
each coordinate derivative and [PadSmooth](Plane/PadSmooth.lean)
gives effective mixed derivative data.

**Lemma 5.3 and Corollary 5.4.** [JetProgram](Plane/JetProgram.lean)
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
estimates for both signs. [SamplePuncture](Plane/SamplePuncture.lean)
computes values by summing exact Taylor coefficients up to a certified
cutoff. [ApproxProfile](Plane/ApproxProfile.lean) controls growth
uniformly in the parameter. [ApproxInterpolation](Plane/ApproxInterpolation.lean)
derives derivative tables for both signs. [Smooth](Plane/Smooth.lean) retains the
inverse-fourth-power variant.

## Sections 6 through 8 and Appendix A

**Theorems 6.2 and 6.8 and Lemmas 6.3–6.7.** [DepartureImplicit](Plane/DepartureImplicit.lean)
constructs the analytic nullcline by local inversion and proves its
uniqueness as a germ. The tests `Departure.single_iff` and
[`Departure.Corner.corner_iff`](Plane/DepartureCornerIff.lean) characterize
departure in the singular charts. They include both signs of the
transverse eigenvalue.

[BlowupJetChain](Plane/BlowupJetChain.lean) computes the transformed
Taylor programs under iterated substitution, multiplication by the
adjugate, and maximal exceptional division. [BlowupAnalytic](Plane/BlowupAnalytic.lean)
proves convergence across the new exceptional axis and the derivative
identity. [BlowupRoots](Plane/BlowupRoots.lean) certifies a complete list
of roots by testing a polynomial identity on a finite grid.
[BlowupJetChild](Plane/BlowupJetChild.lean) includes the rational-ratio
test in the paper.

The [termination proof](Plane/FoliateReduce.lean) works over the reals
and stops when the departure lemmas apply. At a singular endpoint
the incident axes are invariant and at least one eigenvalue is nonzero.
This permits a positive rational ratio. The [rank](Plane/FoliateRank.lean)
counts orders of contact along the exceptional axes. At a minimum
rank any failure must persist away from corners, where the real growth
bound and the branch label give a further descent. [FoliateEffective](Plane/FoliateEffective.lean)
proves a uniform enumerable test for a depth bound on the entire tree
from algebraic Taylor data. Every isolated singularity has an accepted
bound.

[AdaptRefine](Plane/AdaptRefine.lean) refines this first resolution to
the normal form of Lemma 6.3. When the two eigenvalues are p and q
times a common nonzero real, the [linear calculation](Plane/AdaptLinear.lean)
decreases p + q at each remaining resonant point. [RatioBridge](Plane/RatioBridge.lean)
identifies the coefficient test with the geometric adapted-point
condition. [AdaptEffective](Plane/AdaptEffective.lean) computes a
sufficient depth for this stronger conclusion.

[AdaptPlanResult](Plane/AdaptPlanResult.lean) proves
`Foliate.Adapt.resolution`. A partial recursive search outputs a
finite certificate. Every split records the exceptional order,
invariance flag, algebraic direction labels and a grid sampling the
cuts and intervals. Each axial direction has its own check. Every
child reference decreases the rank. [AdaptPlan](Plane/AdaptPlan.lean)
proves soundness. [AdaptPlanExists](Plane/AdaptPlanExists.lean)
collects the finitely many required charts from the depth proof.
[AdaptPlanRE](Plane/AdaptPlanRE.lean) verifies the search. Together
with `BlowupJet.iterated` and `BlowupJet.orientation_pos`, these
results supply the jets and time signs on the computed charts.

[BlowupLiftAngle](Plane/BlowupLiftAngle.lean) proves the bounded-angle
lemma. [BlowupLiftResult](Plane/BlowupLiftResult.lean) treats both
directions of the trajectory correspondence, including divergence of the
original clock. [FoliateLiftRegion](Plane/FoliateLiftRegion.lean) transfers
signed sides and quadrants through a step. [FoliateLiftTerminal](Plane/FoliateLiftTerminal.lean)
proves the endpoint criterion at every terminal point, regular or singular.
[BlowupLiftNonoscillation](Plane/BlowupLiftNonoscillation.lean) also proves
that every analytic scalar observable is eventually constant or strictly
monotone along a directed arc.

[FoliateSign](Plane/FoliateSign.lean) reduces the nullcline sign to a
polynomial jet with an exact residual condition. [FoliateCodeRE](Plane/FoliateCodeRE.lean)
implements this test over the real algebraic numbers. A complete list
of exceptional roots alone would miss regular points. [FoliateGrid](Plane/FoliateGrid.lean)
samples the cuts and all intervening and exterior intervals.
[FoliateInterval](Plane/FoliateInterval.lean) proves that the answer is
constant within each interval. [FoliateAnswer](Plane/FoliateAnswer.lean)
verifies both possible answers through the finite tree.
[FoliateCharacteristic](Plane/FoliateCharacteristic.lean) proves
`AlgebraicSeries.Guess.characteristic` by running the two searches
together. On isolated inputs both time orientations are decidable
using only the program for the convergent algebraic Taylor coefficients.

[ChordOrder](Plane/ChordOrder.lean) proves that successive
crossings of a transverse segment by a simple orbit occur in order.
The proof lifts the arguments of secants on the convex domain of pairs
of distinct ordered times. [LoopRaysAnalytic](Plane/LoopRaysAnalytic.lean)
uses the crossing law and the analytic transverse component to control
the limiting rays of a homoclinic orbit. [Jordan](Plane/Jordan.lean)
proves Lemma 6.6 in chart coordinates. `Transverse.Jordan.vertex` cuts
the curve at the specified vertex. `Transverse.Jordan.sphere` allows
the omitted point of the chart to lie on the curve. Both incident tails
have limiting rays. Outside the vertex disk the proof requires only
continuity and simplicity, so additional vertices are allowed.
[LocalAttraction](Plane/LocalAttraction.lean) proves the first backward
semiorbit lemma and `Transverse.local_attraction` for the original
locally Lipschitz field, with analyticity only at zero. Local attraction
implies that LS and LAS coincide and are equivalent to absence of an
outgoing characteristic trajectory. No completeness or global isolation
hypothesis is needed. [FoliateStability](Plane/FoliateStability.lean)
proves the resulting LS and LAS decisions under local attraction.
Under global attraction the same test also decides GAS. At isolated
zeros outside the monodromic case, `Guess.off_monodromy` decides LS
and LAS without an attraction promise.

[Chain](Plane/Chain.lean) encodes finite Noetherian chains. A row
gives an initial algebraic value and two polynomials for the partial
derivatives. The coordinates may themselves be generators. The
analytic realization and the equilibrium condition are promises.
[ChainDiff](Plane/ChainDiff.lean) differentiates along lines of integer
slope. [ChainGrid](Plane/ChainGrid.lean) recovers a degree-n Taylor
block from n + 1 such directions. [ChainCompiler](Plane/ChainCompiler.lean)
proves the characteristic and stability decisions directly for this
input language. The argument uses no effective bound on a complex disk.

**Example 6.9.** [Quintic](Plane/Quintic.lean) proves
`Quintic.coefficient_example` with both degree-five coefficient lists
given by programs. The origin is the sole zero and attracts every
trajectory for every parameter a. Stability holds exactly for nonzero a.
The proof excludes partial recursive solvers required to halt only on
valid coefficient names, for LS, LAS, and GAS.

**Theorem 7.1 and Lemmas 7.2–7.3.**
[ResolveTree](Plane/ResolveTree.lean) bounds the depth of resolution of an
isolated zero by 1 + m(N − m), where m is the multiplicity and N is a
growth exponent. [ResolveCompact](Plane/ResolveCompact.lean) proves
the converse by compactness and gives a second isolation semidecision.
[ResolveArms](Plane/ResolveArms.lean) proves finite resolution for an
arbitrary nonzero convergent pair, including curves of zeros.
At a persistent branch [ResolvePersist](Plane/ResolvePersist.lean)
proves vanishing of the lower vertical derivatives along a single
analytic center. [ResolveCenterMark](Plane/ResolveCenterMark.lean)
divides out the graph power and identifies the remaining unit. A finite
marked path exists exactly when the equilibrium is nonisolated. The
identity test at marks is described below.

[ProjectLocalDecision](Plane/ProjectLocalDecision.lean) decides whether
a bivariate polynomial with algebraic coefficients is nonzero throughout
a strip 0 < t < r, 0 ≤ u ≤ 1 for some r > 0. The certificate uses a
squarefree polynomial with the same zero set. It tests one fiber in
the first open interval of the projection. A zero along an entire edge
is checked separately. [ProjectTable](Plane/ProjectTable.lean) derives
`AlgebraicSeries.table_isolation` for finite algebraic tables.

[ChainIdentity](Plane/ChainIdentity.lean) decides whether an expression
in a chain vanishes identically near zero. The positive certificate is
a finite list of polynomials vanishing at the initial point. The ideal
they generate contains their derivatives along two independent directions.
[ChainIdealBasis](Plane/ChainIdealBasis.lean) proves existence by finite
generation. [ChainWitness](Plane/ChainWitness.lean) proves sufficiency
using the product rule at every order. [ChainIdealEq](Plane/ChainIdealEq.lean)
checks the required polynomial identities on integer grids.

[ReturnSector](Plane/ReturnSector.lean)
proves the leaf-sign and strip estimates. [ReturnIndicial](Plane/ReturnIndicial.lean)
and [ReturnImplicit](Plane/ReturnImplicit.lean) prove the indicial
polynomial and the finite identity test under the graph hypotheses.
[BranchIdentity](Plane/BranchIdentity.lean) proves the decision in
Lemma 7.3 for the actual finite chain presentation. The input supplies
the two polynomials and the exceptional exponent a. The simple equation
P obtained after division by xᵃ and its solution are promises.
[BranchCode](Plane/BranchCode.lean) computes the shifted coefficients.
[BranchCurve](Plane/BranchCurve.lean) computes the restrictions from
finite polynomial approximations. [BranchRelation](Plane/BranchRelation.lean)
gives the monic relation and [BranchUnit](Plane/BranchUnit.lean)
identifies the tangential derivative on the curve.
[BranchWindow](Plane/BranchWindow.lean) certifies the first shifted
row and a bound beyond all possible indicial roots.

[MarkPull](Plane/MarkPull.lean) computes a finite chain for a point
blow-up. [MarkTrace](Plane/MarkTrace.lean) proves that the original pair
pulled back along a marked path is the divided pair times an exceptional
monomial and an analytic unit. At the terminal point only a power of x
remains. [MarkRows](Plane/MarkRows.lean) detects divisibility by this
power. [MarkTraverse](Plane/MarkTraverse.lean) tests for a transverse
simple zero of the quotient. [MarkTest](Plane/MarkTest.lean) checks that
both components vanish on the resulting implicit curve.

[MarkDecision](Plane/MarkDecision.lean) proves `Chain.isolation` by
running the two searches together, with a separate certificate for an
identically zero germ. [ArmTest](Plane/ArmTest.lean) also tests the
multiplicity of a common branch. [ArmTree](Plane/ArmTree.lean)
checks every direction using finite algebraic covers.
[ArmDepth](Plane/ArmDepth.lean) proves `Resolve.Arm.effective`.
A partial recursive program halts on valid inputs, reporting the
zero germ or a depth that suffices to separate all real branches.
This auxiliary search only returns a depth. The stability algorithm
uses the implicit graphs and sign queries below, so it needs no
ordering of the arms.
[MarkTangent](Plane/MarkTangent.lean) decides the tangency identity in
Section 7 on a supplied chart.
[MarkAttraction](Plane/MarkAttraction.lean) proves `Chain.monodromy` and
`Chain.las_decision_iff`. On finite chains, an LAS algorithm on
monodromic inputs suffices for LAS on the entire domain. The same file
gives two smooth, globally Lipschitz fields with one local code, both
LAS, of which only one is GAS. This last example concerns local data
with smooth extensions.

[Isolation](Plane/Isolation.lean) proves c.e.-completeness of isolation
on one family of polynomial Taylor programs.

[Isolates](Plane/Isolates.lean) gives the finite jet criterion for
isolation. [Growth](Plane/Growth.lean) proves the planar Łojasiewicz
inequality by minimizing a sum of squares on each side of a square.
Weierstrass preparation and a companion matrix bound the nonzero
critical values from below. [IsolateUpper](Plane/IsolateUpper.lean)
proves `Isolates.isolation_exact`. A shifted level avoids the critical
values, a polynomial Bézout identity certifies this fact, and a finite
grid verifies the identity and the strict inequalities at one radius.
This proof needs no real closed field decision procedure.
[GermIsolation](Plane/GermIsolation.lean) specializes the search to
convergent bivariate Taylor programs with exact algebraic coefficients
and no supplied tail information.

[IsolatesOracle](Plane/IsolatesOracle.lean) proves that
the value and bounds interface sufficient for Theorem 2.1 cannot
semidecide isolation even for quadratic polynomials.

[DivideAnalytic](Plane/DivideAnalytic.lean) differentiates the
Weierstrass preparation of a pencil of functions in its parameter.
This gives a division with remainder. [DividePolynomial](Plane/DividePolynomial.lean)
removes the common parameter power of its coefficients. At each step
the order on the chosen axis decreases. [DivideFactor](Plane/DivideFactor.lean)
proves `Divide.primitive` for any nonzero real analytic germ with an
equilibrium at zero. The scalar factor and the residual field are
analytic. The residual field has no zeros in a punctured neighborhood.
This is an existence proof.

[ArmProject](Plane/ArmProject.lean) projects the resolved curves to
a finite family of analytic arcs covering the zero set. The projections
are injective near zero and two distinct punctured branches are disjoint.
[SectorRadial](Plane/SectorRadial.lean) gives radial coordinates on
each half-branch. [SectorSeparate](Plane/SectorSeparate.lean) compares
directions after a common power substitution. [SectorAnalyticFan](Plane/SectorAnalyticFan.lean)
constructs the finite family of complementary sectors.
[SectorFrontier](Plane/SectorFrontier.lean) proves that exactly two
sectors meet at each punctured arm.

[SectorClock](Plane/SectorClock.lean)
changes time on each compact arc. [SectorCompact](Plane/SectorCompact.lean)
retains approximation by interior arcs when taking limits and translating
time. [SectorWinding](Plane/SectorWinding.lean) excludes periods by a
curved slit and extracts a connection. [SectorDirection](Plane/SectorDirection.lean)
uses two arguments measured relative to that same slit to recover a
limiting ray.

[SectorCriterion](Plane/SectorCriterion.lean) proves `Sector.unstable_iff`.
Assume a finite disjoint open cover of the moving points in a disk,
a positive speed change on each piece, a curved slit outside its closure
and complete forward flows with reverses. The reverse divided fields
have isolated equilibria and analytic germs. Instability is equivalent
to the existence of a nonzero trajectory tending to zero with limiting
direction and approximable on each finite interval from the sector.
[SectorCover](Plane/SectorCover.lean) proves this approximation for
interior orbits and locally invariant boundaries. [SectorExample](Plane/SectorExample.lean)
proves instability of the vertical shear even though it has no nontrivial
backward connection.

[SectorModel](Plane/SectorModel.lean) constructs complete representatives.
[SectorReduction](Plane/SectorReduction.lean) multiplies the residual
field by the squared radius, so a regular endpoint is also treated in
infinite time, and chooses the appropriate sign on each sector.
[SectorContact](Plane/SectorContact.lean) and [SectorClassify](Plane/SectorClassify.lean)
prove local invariance or transversality. [SectorSupport](Plane/SectorSupport.lean)
uses local coordinates to prove that a crossing leaves the closed sector.
[SectorLemma](Plane/SectorLemma.lean) proves `Sector.sector_lemma`
for a nonzero analytic germ at a nonisolated equilibrium. Instability
is equivalent to a reversed divided orbit approaching zero in a sector
or on an invariant arm with limiting direction. An orbit approaching
zero anywhere in the closed sector also suffices. The proof needs
no effective description of the sectors.

[SectorOriginal](Plane/SectorOriginal.lean) identifies the interior
case with the search for an outgoing characteristic of the original
field. [SectorTangent](Plane/SectorTangent.lean) and [SectorSlide](Plane/SectorSlide.lean)
reduce motion along an arm to tangency and radial sign.
[SectorField](Plane/SectorField.lean) proves `Sector.instability` for
every nonisolated analytic equilibrium, including a zero germ.
Instability is equivalent to an outgoing characteristic or the
following condition, `Sector.ArmTest`. There are nonzero equilibria
arbitrarily close to zero at which both properties hold.

1. Every limiting direction of the moving field is tangent to the
   zero set. In [SectorLimitTest](Plane/SectorLimitTest.lean) this is
   expressed by testing every local analytic equation of the zero set.
2. Points with strictly positive radial velocity accumulate there.

[ArmJetTest](Plane/ArmJetTest.lean) reduces this condition to a finite
list of sign and equality tests. Pick a direction v = (1,s) with s a
nonnegative integer in which the derivative of some order m is
nonzero at the origin. At a nearby punctured equilibrium z let k be
the first nonvanishing order in direction v, with W its kth derivative.
Then 1 ≤ k ≤ m. On sufficiently short punctured arms the two tests are

1. The derivative of the (k−1)st directional derivative, applied to W,
   is zero.
2. Either k is odd or the inner product of z and W is positive.

[BranchQuery](Plane/BranchQuery.lean) tests a disjunction of conjunctions
of polynomial equalities and strict inequalities in the chain variables
on both sides of an implicit graph. [ArmQuery](Plane/ArmQuery.lean)
proves `Chain.query_decision` for a nonzero germ. It decides whether
such a formula holds at some zeros arbitrarily close to the origin,
excluding the origin. The same program works for every chain and query.

[ArmDecision](Plane/ArmDecision.lean) proves `Chain.arm_test` for every
valid finite chain, including the zero germ. It finds the direction and
order, compiles the tests and runs the query. By `Chain.ls_decision_iff`,
two decisions suffice for LS and are also necessary. They are LS at
monodromic inputs and outgoing characteristics at nonisolated inputs
where the boundary test is negative.

[ShearSync](Plane/ShearSync.lean) follows two Taylor programs through
the same charts. One tracks the equilibrium set. The other applies
the adjugate to the field at each step. They can lose different powers
of the exceptional coordinate. The punctured zeros of the latter are
exactly the zeros of the former off the exceptional axes.

At a marked graph [ShearOrder](Plane/ShearOrder.lean) finds the exact
common transverse order on the punctured graph.
[ShearDivide](Plane/ShearDivide.lean) proves the analytic quotient has
no other nearby zero. [ShearJet](Plane/ShearJet.lean) computes the
straightened Taylor coefficients from integer rays, and
[ShearTangency](Plane/ShearTangency.lean) identifies both axis flags.
[ShearArc](Plane/ShearArc.lean) accounts for the change in time
orientation on each side. [ShearSearch](Plane/ShearSearch.lean) certifies
the remaining depth separately at each split.

[ShearDecision](Plane/ShearDecision.lean) proves `Chain.all_characteristics`
on every valid finite input. Thus `Chain.nonisolated_ls` and
`Chain.stability_off_monodromy` no longer need auxiliary decisions.
`Chain.ls_iff_monodromic` and `Chain.las_decision_iff` reduce the two
unrestricted decisions to their respective monodromic cases.
[ShearPolynomialTests](Plane/ShearPolynomialTests.lean) includes
`Evolution.PolynomialChart.Rational.polynomial_nonisolated` and
`polynomial_off_monodromy` for arbitrary degree.

[TaylorJumpDefs](Plane/TaylorJumpDefs.lean) represents a search relative
to the halting problem by an enumerable check and a finite list of
nonhalting claims. [TaylorJumpIterate](Plane/TaylorJumpIterate.lean)
flattens proofs of arbitrary finite depth into a single certificate.
[TaylorJump](Plane/TaylorJump.lean) turns complementary searches into
a single primitive recursive predictor. Eventually the least correct
certificate survives every stage and all smaller false ones have failed.

[TaylorShear](Plane/TaylorShear.lean) computes the coefficients in
straightened coordinates. [TaylorTip](Plane/TaylorTip.lean) and
[TaylorLevel](Plane/TaylorLevel.lean) check multiplicities and invariant
axes by testing for nonzero coefficients. [TaylorSearchTests](Plane/TaylorSearchTests.lean)
proves `Guess.all_characteristic_tests` without isolation or tail bounds.
[TaylorSign](Plane/TaylorSign.lean) tests signs on both sides of a
resolved graph, including identities on it. [TaylorAsk](Plane/TaylorAsk.lean)
lifts the test to the punctured zero set. [TaylorArmTest](Plane/TaylorArmTest.lean)
checks the derivative conditions of `Sector.jet_iff` with these tests.

[TaylorStability](Plane/TaylorStability.lean) proves
`AlgebraicSeries.Guess.nonisolated_oracle` for both answers and
`nonisolated_test` for the resulting limit prediction. These include the
identically zero germ. This completes the oracle part of Theorem 7.1.

**Theorem 8.1, Lemmas 8.2–8.3 and Corollary 8.4.**
[LocalQuery](Plane/LocalQuery.lean) defines a reduction that may return an
answer directly or query the other property once.
[LocalQueryChain](Plane/LocalQueryChain.lean) proves `Chain.local_queries`
on valid finite chain codes, including independence from the representative
of a germ. [LocalQueryPolynomial](Plane/LocalQueryPolynomial.lean)
and [LocalQueryTable](Plane/LocalQueryTable.lean) implement both
directions on arbitrary-degree rational codes and on exact algebraic
tables of fixed or variable degree. Each algorithm first decides
monodromy. It resolves both questions directly off monodromy. Otherwise
it reverses the field and complements the one oracle answer.

[Incoming](Plane/Incoming.lean) treats an isolated analytic equilibrium
with a nonconstant incoming semiorbit. In this case LS and LAS
coincide. Both hold exactly when there is no outgoing characteristic
trajectory. Analyticity and isolation are local assumptions.

[AlgebraicCharacteristic](Plane/AlgebraicCharacteristic.lean) relates
characteristic arcs to the maximal flow by shifting time to a tail on
which the equation holds. `AlgebraicSeries.Guess.Untailed.cases` proves
the three conclusions for a named germ. A nonisolated zero precludes
LAS. An outgoing characteristic arc precludes LS. At an isolated zero,
an incoming arc without an outgoing arc implies LAS.

On the monodromic promise, zero is isolated and neither time direction
has a characteristic arc. [ChooseRayAxis](Plane/ChooseRayAxis.lean)
proves that the positive real ray is transverse near zero. A reflection
orients the crossings. [ChooseRaySelection](Plane/ChooseRaySelection.lean)
certifies the orientation and a disk from the exact jets and remainders.
[SlitRadius](Plane/SlitRadius.lean) searches for one rational start whose
entire first return stays in that disk. [Monodromy](Plane/Monodromy.lean)
extends this one certificate to every smaller positive radius. It proves
the order of the returns, shrinking arcs, and a positive lower bound
on the times. [HitAnalytic](Plane/HitAnalytic.lean) proves analyticity of
the return time and radius on the open interval.

[SlitCompute](Plane/SlitCompute.lean) computes both functions at a named
real radius in the interval. [SlitDetect](Plane/SlitDetect.lean) checks
departure, avoidance of the closed ray, and arrival separately to exclude
later crossings. [SlitProgram](Plane/SlitProgram.lean) combines the disk
and interval searches. [SlitDualNames](Plane/SlitDualNames.lean) computes
the two inverse return germs in the original coordinates. It proves LS
of F iff LAS of −F fails, and LAS of F iff LS of −F fails. These equivalences
and the co-c.e. center test need no finiteness assumption.

[AlgebraicSeriesLocal](Plane/AlgebraicSeriesLocal.lean) constructs a
Lipschitz extension from an enumerable coefficient graph and a single
absolute tail certificate on a disk. The extension preserves both
stability predicates. [GermClassification](Plane/GermClassification.lean)
proves `AlgebraicSeries.local_dual` and `local_center` for the original
field using integral curves. The center predicate includes LS and a
punctured neighborhood of periodic points.

[ReturnHilbert](Plane/ReturnHilbert.lean) injects switches of strict
sign into distinct periodic orbits. [GerkoSection](Plane/GerkoSection.lean)
excludes stationary points on the section. [PolynomialSeries](Plane/PolynomialSeries.lean)
compiles finite tables and proves that they cover exactly the polynomial
fields of the indicated degree bound with real algebraic coefficients
and zero constant term. [PolynomialMonodromy](Plane/PolynomialMonodromy.lean)
uses this representation in a joint LS and LAS predictor.

In the [Lean 4.35 build](uniform/Applications.lean), `Uniform.table`
proves that, for each d, one primitive recursive predictor works on
every monodromic table of degree at most d and changes its pair of
answers at most 1 + B times. The proof obtains B from the upstream
theorem before the table is chosen. The predictor never queries B.
[ProjectTable](Plane/ProjectTable.lean) and
[ProjectTableTests](Plane/ProjectTableTests.lean) derive the preliminary
decisions at isolated zeros. `Uniform.isolated` gives a computable joint
predictor with the same revision bound on every isolated table.
`Uniform.asymptotic` gives the LAS bound on every table, since
nonisolated zeros fail LAS. `AlgebraicSeries.table_all_bound` uses
the nonisolated LS decision and requires only the uniform cycle bound.

[PolynomialGerm](Plane/PolynomialGerm.lean) transfers isolated cycles
between fields agreeing locally. [ProjectPolynomialGerm](Plane/ProjectPolynomialGerm.lean)
uses both characteristic tests. `Uniform.isolated_germs` gives one
predictor for isolated polynomial germs of arbitrary degree when the
name supplies only exact algebraic Taylor coefficients. Neither the
degree nor the disk of agreement is needed. There is no uniform
revision claim for that representation.

**Appendix A.** [PassageSystem](Plane/PassageSystem.lean) treats a finite
chain of deterministic passage equations. [PassageSystemChain](Plane/PassageSystemChain.lean)
handles reversed transitions. [PassageSystemFlow](Plane/PassageSystemFlow.lean)
proves that a whole isolated periodic orbit sufficiently near zero yields
an isolated solution of the system. Finiteness of those isolated solutions
then gives `NoSmallIsolated`. [PassageSystemPredict](Plane/PassageSystemPredict.lean)
allows a different auxiliary section from the one the algorithm uses.
The [Lean 4.35 integration](uniform/Applications.lean) supplies the
finiteness step for `Plane.Uniform.Coded.Word`. The return agrees near
zero with a finite circuit of transitions. Each transition graph has
a local equation coded over the source channels of the upstream proof.
`LocalCode.of_regular` derives a local graph equivalence from vanishing
along the continuous graph and a nonzero output partial. Reversed edges
use the same forward code. After a common restriction, `trim_finite`
applies the upstream theorem to the full tuple of matching equations.
`Word.noSmall` excludes small isolated periodic orbits and `germs`
yields stabilizing LS and LAS predictions from exact coefficients.
[CircuitTerminal](Plane/CircuitTerminal.lean) excludes singular free
points and proves the opposite signs at a corner.
[CircuitInvariant](Plane/CircuitInvariant.lean) excludes a transverse
exceptional curve by projecting a characteristic trajectory at a
neighboring regular point. [CircuitInduction](Plane/CircuitInduction.lean)
propagates the two local comparisons through the tree of blow-ups.
The comparison uses a label constant along curves tangent to the field.
On a line of slopes the comparison holds on punctured intervals.
Overlapping intervals identify the labels even if one does not know
the value on the central direction itself.

[CircuitRegular](Plane/CircuitRegular.lean) solves for an analytic
change of section along a regular edge. [CircuitHyper](Plane/CircuitHyper.lean)
linearizes the equation on one axis of a hyperbolic corner.
[CircuitHyperTransition](Plane/CircuitHyperTransition.lean) proves
positivity, strict ordering and convergence to zero at the exit.
[WeakNormalize](Plane/WeakNormalize.lean) removes the dependence on
the fast variable through any prescribed finite order.
[WeakAdditive](Plane/WeakAdditive.lean) constructs the analytic
coordinate at a weak corner, and [WeakLaw](Plane/WeakLaw.lean)
returns the exit to a straight section. [CircuitCorner](Plane/CircuitCorner.lean)
accounts for the possible signs, swaps and changes of clock.

[CircuitSlit](Plane/CircuitSlit.lean) uses the radius of the first hit
of a ray as a label. [CircuitReturn](Plane/CircuitReturn.lean) shows
that on the two sides of the ray one obtains the first-return germ
and the identity. In [Links](uniform/Links.lean), `Linked P g` means that
P agrees with g after a finite sequence of coded changes. This relation
is symmetric and transitive. [Endpoints](uniform/Endpoints.lean) and
[Laws](uniform/Laws.lean) verify the two endpoint operations with the
upstream domains and prove that all local changes preserve this relation.
Thus `Linked P id` holds and `Linked.word` supplies the circuit for P.
[Analytic](uniform/Analytic.lean) proves `Uniform.nonaccumulation`,
`Uniform.analytic` and `Uniform.chains` without a finiteness hypothesis
on the input field.

**Remark 8.5.** [NestedWinding](Plane/NestedWinding.lean) rules out
a closed logarithm for a transverse first return to a ray.
[Nested](Plane/Nested.lean) proves that two distinct fixed points
give disjoint cycles, with the smaller cycle and its bounded component
strictly inside the larger one. The proof needs no information about
equilibria away from the section.

[RevisionNumber](Plane/RevisionNumber.lean) defines `Changing` by
a transverse section and a return displacement with both signs
arbitrarily close to its zero. Each such orbit is a limit cycle in the
upstream definition. [RevisionSections](Plane/RevisionSections.lean)
applies the count to the actual section after reversing the reflection.
[RevisionTables](Plane/RevisionTables.lean) includes the decisions at
nonmonodromic inputs. In the [combined build](uniform/Revision.lean),
`Uniform.nested_all` bounds the number of revisions by one plus the
maximum size of a nested family certified on these sections.
`Uniform.nested_bound` permits any bound on such families, in particular
the paper’s N(d), which also counts families on other sections.
The algorithm receives no cycle count as input.

[RotationExtension](Plane/RotationExtension.lean)
and [RotationSection](Plane/RotationSection.lean) construct the analytic
return for a locally Lipschitz field with analytic germ and linear part J.
[Center](Plane/Center.lean) proves that two queries to either stability
predicate detect a center in a family with computable reflected reversal.

The formal proof computes focal quantities via homogeneous Lyapunov
polynomials. [FocalSolve](Plane/FocalSolve.lean) solves the homogeneous
equation at each order. [FocalRecursion](Plane/FocalRecursion.lean)
and [FocalLimit](Plane/FocalLimit.lean) prove that the first surviving
coefficient of the displacement is π times the corresponding focal
quantity. [FocalSigns](Plane/FocalSigns.lean) gives the strict alternatives,
the center criterion and a nonuniform finite cutoff over a Noetherian
coefficient algebra. [FocalSearch](Plane/FocalSearch.lean) proves both
semidecisions from exact homogeneous jet names by enumerating finite
certificates. [FocalDecision](Plane/FocalDecision.lean) gives the oracle
equivalences. [FocalRational](Plane/FocalRational.lean) implements rational
coefficients. [FocalAlgebraic](Plane/FocalAlgebraic.lean) implements
arithmetic and comparisons for all real algebraic numbers, using
isolating intervals and primitive-element certificates.
[FocalDegree](Plane/FocalDegree.lean) specializes the cutoff to
polynomials. [FocalFinite](Plane/FocalFinite.lean) gives decisions
for the center, LS and LAS at each fixed degree with linear part J.
The proof supplies no computable function of the degree.

[ReflectSeries](Plane/ReflectSeries.lean) groups the exact bivariate
coefficients by total degree. [ReflectSeriesRow](Plane/ReflectSeriesRow.lean)
checks both homogeneous polynomials in each resulting row.
[ReflectGerm](Plane/ReflectGerm.lean) proves the criteria for any
representative of the germ. In [ReflectResult](Plane/ReflectResult.lean),
`Focal.Input.taylor` semidecides instability and LAS at linear part J
without a radius or tail bound.

[ReflectOracle](Plane/ReflectOracle.lean) proves the four reductions in
`Search.CenterReductions`. A center test uses at most two stability
queries. Each stability test uses one distinct center query and the
strict tests. All queries preserve the promise. [ReflectFinite](Plane/ReflectFinite.lean)
specializes the reductions to `Chain.center_decisions`,
`Evolution.PolynomialChart.Rational.center_decisions`,
`AlgebraicSeries.table_center_decisions` and
`AlgebraicSeries.variable_center_decisions`. The transformations act
directly on [chain codes](Plane/ReflectChain.lean), [rational polynomial
codes](Plane/ReflectPolynomial.lean) and [tables](Plane/ReflectPolynomialTable.lean).
`Search.CenterReductions.decides` gives the decision equivalences.

## Sections 9 and 10

**Theorem 9.1.** [TaylorDegrees](uniform/TaylorDegrees.lean) proves
`Uniform.taylor_degrees` on the common decoder in
[SeriesDegree](Plane/SeriesDegree.lean). For valid entire rational
programs both local predicates have Turing degree 0′. With linear part J,
LS is co-c.e.-complete and LAS is c.e.-complete. GAS is Π⁰₂-complete
on the full domain.

[SeriesLocal](Plane/SeriesLocal.lean) converts each rational coefficient
to algebraic names. [SeriesJump](Plane/SeriesJump.lean) asks whether a
later prediction ever disagrees with the current answer.
`Search.HaltOn` requires termination on every valid index.
For the converse, every oracle correct on valid indices computes
universal halting. [SeriesSparse](Plane/SeriesSparse.lean) produces valid
indices with linear part J for both reductions, including on nonhalting
inputs. [SeriesDegree](Plane/SeriesDegree.lean) also proves the two
strict semidecisions on that domain.

[Taylor](Plane/Taylor.lean) proves co-c.e.-complete LS
and c.e.-complete LAS on the sparse families with linear part J.
[LocalProgram](Plane/LocalProgram.lean) and [Binomial](Plane/Binomial.lean)
give rational coefficient queries and absolute tail bounds for the
homogeneous blocks. The one-circle construction below supplies the
Π⁰₂ lower bound for GAS. [SeriesOracle](Plane/SeriesOracle.lean) derives the three general
bounds of Theorem 2.1 from individual coefficient approximations and
absolute tail estimates. [SeriesOracleExact](Plane/SeriesOracleExact.lean)
proves the Π⁰₂ GAS upper bound for exact rational Taylor programs using
multi-indices and total-degree tail bounds.
[SeriesOracleComplete](Plane/SeriesOracleComplete.lean) proves
`Euler.Net.Series.gas_complete` on the promise domain of pairs of
program indices. The proof translates both variants of the one-circle
construction into these names. [AlgebraicSeries](Plane/AlgebraicSeries.lean) also derives the three
general upper bounds from exact algebraic Taylor names with global
absolute tails. [AlgebraicSeriesGuess](Plane/AlgebraicSeriesGuess.lean)
removes the supplied tail bound for local prediction. The search increases
a proposed geometric bound when a coefficient disproves it. After the
last increase the predictor runs on a valid name, with the original
stage counter. Convergence near zero is still promised.

[GermPredictor](Plane/GermPredictor.lean) supplies the isolation test.
In [FoliateCharacteristic](Plane/FoliateCharacteristic.lean),
`AlgebraicSeries.Guess.isolated_predictions` now uses only local
analytic nonaccumulation beyond the isolated input assumptions.
[TaylorStability](Plane/TaylorStability.lean) proves
`Guess.all_predictions` for arbitrary promise domains assuming only
local analytic nonaccumulation. For polynomial germs of arbitrary
degree, `Guess.all_polynomial_germs` replaces that hypothesis with
`Hilbert16.ODE.Uniform`.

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
and outer entry radius 2. [Uniform](Plane/Uniform.lean) proves the optional strengthening
with a common integer Lipschitz bound of 3 · 4⁴⁰⁰ + 1. Gaussian damping
preserves the classification. The proof includes the signed coefficient
and tail programs, semistability, and the exact basin on negative inputs.

**Theorem 10.1, Lemma 10.2, Corollary 10.3 and Proposition 10.4.**
[FlowChart](Plane/FlowChart.lean) gives the chart formulas and their
analyticity. [PoleRaysClock](Plane/PoleRaysClock.lean) proves preservation
of orbits and GAS under the change of speed.
[PoleRaysAnalytic](Plane/PoleRaysAnalytic.lean) establishes the ray tests,
including opposite connections via a chart avoiding the crossing points.
[PoleRays](Plane/PoleRays.lean) proves the two-pole alternative, the
equivalence with GAS for one orientation and the entry criterion for the
original maximal polynomial flows. The degree is arbitrary.

[PoleRaysUniversal](Plane/PoleRaysUniversal.lean) covers rational
polynomials with zero constant term. It gives a compact entry search
using exact rational evaluations on the Euclidean disk.
[PoleProjectSquare](Plane/PoleProjectSquare.lean) and
[PoleProjectMargin](Plane/PoleProjectMargin.lean) prove a projection
test for zeros over the entire punctured radial line. The projection
uses a Bézout identity with the derivative and both endpoints.
[PoleProjectSound](Plane/PoleProjectSound.lean) proves that real and
algebraic nonvanishing agree. [PoleDecideData](Plane/PoleDecideData.lean)
computes the Taylor programs in both charts, including the speed factor.
[PoleDecideOrbit](Plane/PoleDecideOrbit.lean) identifies the two forbidden
orientations. [PoleDecision](Plane/PoleDecision.lean) proves
`Evolution.PolynomialChart.Rational.two_pole` from the rational table
alone. This includes decidability of GAS in the absence of periodic
orbits and both relative reductions. The unrestricted
polynomial GAS problem is open in the manuscript.

[PoleProbeBounds](Plane/PoleProbeBounds.lean) computes bounds and
exact rational values for the original field before rescaling time.
[PoleProbe](Plane/PoleProbe.lean) proves `crossing_certificates` and
`hyperbolic_certificates` for arbitrary degree. The union of the
two-pole rejections and strict transverse returns is enumerable and
always rules out GAS. It finds every negative instance under the
promise of Corollary 10.3.

[WindingAnnulus](Plane/WindingAnnulus.lean) gives the period-annulus
dichotomy. [AnalyticEvolution](Plane/AnalyticEvolution.lean) and
[PassageChart](Plane/PassageChart.lean) construct analytic return
charts by local inversion and two successive passages. The
[orbit correspondence](Plane/GerkoOrbitImage.lean) identifies
geometric periodic orbits with the real-coordinate definition of
`Hilbert16.ODE.Orbit`. [GerkoBridge](Plane/GerkoBridge.lean) transfers
the isolated-cycle bound to the rescaled flow. This gives the
dichotomy under the class promise. The main build makes the
degree-uniform hypothesis explicit. The separate Lean 4.35 theorem
[`Uniform.annulus`](uniform/Applications.lean) supplies its proof.

**Remark 10.5.** [SphereFlow](Plane/SphereFlow.lean) describes the
two charts and the promises on the complete flow.
[SphereNorth](Plane/SphereNorth.lean) identifies the characteristic
test in the inverted coordinates. [SphereEntry](Plane/SphereEntry.lean)
combines those tests with the two finite-time searches.
[Sphere](Plane/Sphere.lean) proves `Sphere.decide` and `Sphere.smooth`.
The latter uses smooth tables in one chart and exact algebraic Taylor
coefficients at both poles. The searches need no radii or tail bounds
for the two analytic germs.

For the contrasting family, [Globe](Plane/Globe.lean) proves
`Escape.Globe.remark`. [GlobeFlow](Plane/GlobeFlow.lean) matches
the two flows by inversion, and [GlobeDynamics](Plane/GlobeDynamics.lean)
rules out nonconstant periodic orbits. The south pole is a hyperbolic
sink. The north pole is flat, nonanalytic and in every local Gevrey
class of order greater than one. Both charts have
[effective derivative tables](Plane/GlobeData.lean). Deciding whether
all regular orbits tend to the south pole is Π⁰₂-complete on the family.

## Section 11 and Appendices B and C

**Lemma B.1.** [CrossFamily](Plane/CrossFamily.lean) proves
`Cross.classified_exists`. Each accepted label corresponds to exactly two
simple crossings, different labels have disjoint pairs, and there are no
unassigned crossings. The same construction gives an entire extension,
syntax and derivative bounds. [CrossCount](Plane/CrossCount.lean) gives a
bijection and the exact cardinality of the set of invariant circles.

**Theorem 11.1.** [CrossDataResults](Plane/CrossDataResults.lean)
proves `Cross.effective_outside`, including boundedness, a global
Lipschitz bound, hyperbolicity and uniform derivative tables.
[CrossComplete](Plane/CrossComplete.lean) proves
`Cross.gas_complete` for the explicit family with zero or two circles.
It also proves that no computable outer bound covers all its circles.
[CrossCircle](Plane/CrossCircle.lean) gives boundedness of the forward
orbits. [CrossHyperbolic](Plane/CrossHyperbolic.lean) computes the
transverse equation and its multiplier. [ProbeUpper](Plane/ProbeUpper.lean)
proves `Probe.Data.global_upper` for a unique Lyapunov stable equilibrium,
bounded positive trajectories and hyperbolic periodic orbits.
[AngularGlobal](Plane/AngularGlobal.lean) enumerates lower bounds on
the number of distinct periodic orbits, proves the bounds on finiteness
and infinitude, and excludes a single cycle under local attraction.
[AngularDecision](Plane/AngularDecision.lean) decides GAS when suitable
inner and outer radii are given. [AngularRay](Plane/AngularRay.lean)
identifies the radial test with a transverse first-return test.

[CycleCertificate](Plane/CycleCertificate.lean) proves that a sign-changing
return admits a rational transverse segment and a rational time window.
[ProbeFlow](Plane/ProbeFlow.lean) encloses the partial flow on rational
space-time boxes. [ProbeCompact](Plane/ProbeCompact.lean) proves that a
finite grid suffices for the compact quantifiers.
[ProbeDetection](Plane/ProbeDetection.lean) constructs a single enumeration
from the forward field oracle. It can check the entire plane or an
arbitrary disk of reciprocal integer radius.

**Theorem 11.2 and Appendix C.** [CrossDataExact](Plane/CrossDataExact.lean)
uses exp(−T), where T is inverse squared radius.
`Cross.effective_single` proves the two classifications for the angular
family, including the smooth names, common Taylor jet and hyperbolicity
of the actual returns. `Cross.universal_complete` gives another
realization with exp(−T⁴).
[AngularUpper](Plane/AngularUpper.lean) derives the angular upper bounds
from point evaluations and box bounds under hyperbolicity of the
one-turn map. The globally attractive example of Section 4 supplies the
lower bound without small cycles.

[WindingIndex](Plane/WindingIndex.lean) uses average velocities to
deform a tangent vector to a half-period chord. Such a chord reverses
sign after half a period and cannot have a closed logarithm.
[WindingTrap](Plane/WindingTrap.lean) proves nonzero winding in a disk
where zero is the only equilibrium, and trapping by arbitrarily small
cycles. [CycleLimit](Plane/CycleLimit.lean) proves the needed local
limit-set result for partial flows. [ProbeExit](Plane/ProbeExit.lean)
enumerates the backward exit test using the same forward oracle.
`Probe.Data.local_upper` proves the Π⁰₂ and difference-class bounds for
LS and LAS. `Probe.Data.no_small` proves both Π⁰₂ upper bounds when
there are no arbitrarily small periodic orbits. Neither requires a
bound on the periods or a supplied isolating neighborhood. The proof
uses hyperbolicity to ensure a sign change on sufficiently small cycles.
The search itself needs no derivative or winding test.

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
is positive and differs from one.

[Multiplier](Plane/Multiplier.lean) proves `Cross.return_variation`
and `Joint.return_variation`. The nonlinear section return derivative
equals the multiplier for the normal component of the variational equation.
[JointDataUniform](Plane/JointDataUniform.lean) constructs tables
for every mixed derivative of the joint field. [JointDataResult](Plane/JointDataResult.lean)
proves `Joint.effective_joint` with the canonical flow used by the upper bound.

**Proposition 11.3.** [SpiralUpper](Plane/SpiralUpper.lean) proves
`Spiral.upper` for fields with angular velocity one on the focus promise.
[SpiralSection](Plane/SpiralSection.lean) constructs a local return
section without assuming completeness. [TurnTest](Plane/TurnTest.lean)
includes the remaining time between the last rational mesh point and 2π.

[PredictionResult](Plane/PredictionResult.lean) proves
`Return.Focus.reduction`. One pair of elementary score formulas suffices
for all convergent computable binary predictors. The reduction uses
a primitive recursive change of parameter. The event marker uses the
product v(v + ℓ) in place of four squares, with the same target π²(j + 1).
[PredictionSmooth](Plane/PredictionSmooth.lean) proves the common jet.
[FocusAnalytic](Plane/FocusAnalytic.lean) proves that there are finitely
many periodic orbits. Its proof constructs analytic dependence through
a full turn, including at inverse squared radius zero, by solving an ODE
in a space of holomorphic functions. [SampleFocus](Plane/SampleFocus.lean)
computes the score arguments exactly on the rational grid and encloses
the remaining transcendental functions. [ApproxFocus](Plane/ApproxFocus.lean)
proves `Return.Focus.field_uniform` under the same syntax and positivity
hypotheses as the reduction. The smooth names include every derivative
on every compact box.

**Proposition 11.4.** [CrossDataOscillator](Plane/CrossDataOscillator.lean)
proves `Oscillator.Family.field_uniform` and `field_jet` in Cartesian
coordinates. `Oscillator.effective_oscillator` combines the names
and common jet with the dynamical conclusion.
[OscResults](Plane/OscResults.lean) proves
`Oscillator.oscillator_unconditional` for every prescribed common jet order.
The construction includes complete forward and reverse evolutions,
an entire restoring force, negative divergence, exclusion of nonconstant
periodic solutions, and Π⁰₂-completeness and undecidability of GAS. The
local flow construction discharges the flow hypothesis in the earlier
formulation in the same file.

## Scope

The main build separates local nonaccumulation from the prediction
argument. The Lean 4.35 build supplies the proof of nonaccumulation
and combines it with the predictions.
The uniform derivative tables cover inversion, both smooth local
reductions, the focus, the two circle constructions, the joint family
and the oscillator. The unrestricted polynomial GAS problem remains
an open question in the manuscript.
