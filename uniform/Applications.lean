import Solution
import Hilbert16.Interior.BridgeGraph
import Hilbert16.Interior.BridgeElimination
import Plane.PassageSystemPredict
import Plane.GerkoConsequences
import Plane.TableBranches
import Plane.ProjectTable
import Plane.ProjectPolynomialGerm
import Plane.PolynomialGerm
import Plane.ShearPolynomialTests
import Plane.TaylorStability

/-! # Polynomial fields and local passage equations with Gerko's proof -/

namespace Plane.Uniform
open Plane.Evolution.PolynomialChart Plane.Return.Predictor

/-- The integer B is chosen before the coefficients, section, and sign tests. -/
theorem predictions (d : ℕ) : ∃ B, DegreePrediction d B :=
  polynomial_predictions Hilbert16.ODE.degree_uniform d

open Filter

/-- Monodromic inputs require neither a return section nor a cycle bound. -/
theorem monodromic (d : ℕ) :
    ∃ B : ℕ, ∀ (D : ℕ → Prop) (C : ℕ → ℕ → ℕ → ℂ) (b : ℕ → Evolution ℂ),
      ChooseRay.Names D (fun i => original d (C i)) b (fun i => raw d (C i)) →
      ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
        (∀ᶠ n in atTop, Correct (original d (C e)).LS (original d (C e)).LAS (G e n)) ∧
        (Changes (G e)).Finite ∧ (Changes (G e)).ncard ≤ 1 + B :=
  ChooseRay.Names.polynomial_uniform Hilbert16.ODE.degree_uniform d

/-- The predictor reads a finite table of real algebraic coefficients. -/
theorem table (d : ℕ) : ∃ B, AlgebraicSeries.TablePrediction d B :=
  AlgebraicSeries.table_uniform Hilbert16.ODE.degree_uniform d

/-- The same revision bound covers all isolated equilibria. -/
theorem isolated (d : ℕ) : ∃ B, AlgebraicSeries.IsolatedTables d B :=
  AlgebraicSeries.isolated_bound Hilbert16.ODE.degree_uniform d

/-- LAS is covered even when the zero is nonisolated. -/
theorem asymptotic (d : ℕ) : ∃ B, AlgebraicSeries.AsymptoticTables d B :=
  AlgebraicSeries.asymptotic_bound Hilbert16.ODE.degree_uniform d

open AlgebraicSeries in
/-- One revision bound covers every algebraic table of the given degree,
including tables with a nonisolated equilibrium at the origin. -/
theorem all_tables (d : ℕ) : ∃ B, AllTables d B :=
  table_all_bound Hilbert16.ODE.degree_uniform d

/-- Rational polynomial tables may have different degrees. -/
theorem rational : AlgebraicSeries.Guess.Predictions (fun _ => True) Rational.polynomial :=
  Rational.polynomial_predictions Hilbert16.ODE.degree_uniform

open AlgebraicSeries AlgebraicSeries.Guess Euler.Net in
/-- The Taylor program need supply no degree bound or isolation test. -/
theorem all_germs {g : Isolates.Graph} {D : ℕ → Prop} {F : ℕ → ℂ → ℂ}
    (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (F e)))
    (hp : ∀ e, D e → PolynomialAtZero (F e)) :
    Predictions D F :=
  all_polynomial_germs Hilbert16.ODE.degree_uniform hg h hp

open AlgebraicSeries AlgebraicSeries.Guess Euler.Net in
theorem isolated_germs {g : Isolates.Graph} {D : ℕ → Prop} {F : ℕ → ℂ → ℂ}
    (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (F e)))
    (hi : ∀ e, D e → Cycle.Isolated (F e))
    (hp : ∀ e, D e → PolynomialAtZero (F e)) :
    Predictions D F :=
  polynomial_isolated Hilbert16.ODE.degree_uniform hg h hi hp

open AlgebraicSeries AlgebraicSeries.Guess Euler.Net in
/-- One procedure covers all monodromic polynomial germs, even without
an input degree, radius of agreement, or convergence bound. -/
theorem unbounded_degree {g : Isolates.Graph} {D : ℕ → Prop} {F : ℕ → ℂ → ℂ}
    (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (F e)))
    (hm : ∀ e, D e → Monodromic (F e))
    (hp : ∀ e, D e → PolynomialAtZero (F e)) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
      ∀ᶠ n in atTop, Correct (ODE.LS (F e)) (ODE.LAS (F e)) (G e n) :=
  AlgebraicSeries.Guess.polynomial_predictions Hilbert16.ODE.degree_uniform hg h hm hp

/-- The two-pole class has a global center or finitely many isolated cycles. -/
theorem annulus (d : ℕ) (C : ℕ → ℕ → ℂ) (h : Class d C) :
    (∀ x, x ≠ 0 → (original d C).Returns x) ∨
    (((forward d C).Cycle '' (forward d C).Cycles).Finite ∧
      ∀ x ∈ (forward d C).Cycles, (forward d C).IsolatedCycle x) :=
  polynomial_annulus Hilbert16.ODE.degree_uniform d C h

end Plane.Uniform

namespace Plane.Uniform.Coded
open Hilbert16.Interior.Bridge
open Set Filter Topology Return Return.PassageSystem Return.Predictor
noncomputable section

/-- Gerko's source channels determine the permitted atoms. -/
def primitives : Set Atom := {a | a.Channels sourceRings}

open Hilbert16 in
/-- The identity jet already suffices to rule out an infinite list of
distinct isolated zeros of a coded map. Its domain may be open at the
singular end of the passage. -/
theorem finite {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {U : Set X} {f : X → Y} (h : Code primitives U f) : (U ∩ isolatedZeros f).Finite := by
  have ht : Tests primitives := tests_of_channels (fun _ ha => ha) initial_source
  obtain ⟨W,ho,hs,⟨L⟩⟩ := h
  by_contra hn
  let e := Set.Infinite.natEmbedding _ hn
  let z := fun i => (e i).val
  have hi : Function.Injective z := Subtype.val_injective.comp e.injective
  have hz : ∀ i, z i ∈ U ∩ isolatedZeros f := fun i => (e i).property
  have hj : RationalJet f (ContinuousLinearMap.id ℝ X) W f :=
    (JetPoly.leaf (π := ContinuousLinearMap.id ℝ X) (Jet.base (h := f))).rational
  obtain ⟨A⟩ := L.tested ho ho (fun _ hx => hx) hj z (fun i => ⟨hs (hz i).1, (hz i).2.1⟩)
  exact A.test.impossible_of_elimination (A.eliminate ht) hi (fun i => (hz i).2)

/-- On sufficiently small positive arguments the passage graph is the
zero set of a coded function on an open domain. -/
def LocalCode (a : ℝ) (p : Passage) : Prop :=
  ∃ V : Set (ℝ × ℝ), ∃ d : ℝ × ℝ → ℝ, IsOpen V ∧ Code primitives V d ∧
    ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 a, p.graph x y ↔ (x,y) ∈ V ∧ d (x,y) = 0

variable {n : ℕ} {S : PassageSystem n} {a : ℝ}

/-- One common residual suffices, even when the graph equivalence
is known only as a germ at each physical graph point. -/
theorem LocalCode.of_germ {p : Passage} {V : Set (ℝ × ℝ)} {d : ℝ × ℝ → ℝ}
    (hd : Code primitives V d) (hg : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 a, p.graph x y →
      ∀ᶠ z in 𝓝 (x,y), z ∈ V ∧ (p.graph z.1 z.2 ↔ d z = 0)) : LocalCode a p := by
  let U := interior {z : ℝ × ℝ | z ∈ V ∧ (p.graph z.1 z.2 ↔ d z = 0)}
  have hsub {z : ℝ × ℝ} (hz : z ∈ U) : z ∈ V ∧ (p.graph z.1 z.2 ↔ d z = 0) := by
    have hk := interior_subset hz
    exact hk
  refine ⟨U,d,isOpen_interior,hd.mono (fun _ hu => (hsub hu).1),fun x hx y hy => ?_⟩
  constructor
  · intro h
    have hu : (x,y) ∈ U := mem_interior_iff_mem_nhds.mpr (hg x hx y hy h)
    exact ⟨hu,(hsub hu).2.mp h⟩
  rintro ⟨hu,he⟩
  exact (hsub hu).2.mpr he

/-- A coded scalar function has a strict derivative at every point
of its domain. Apply the lift construction also to its derivative. -/
theorem strict_at {V : Set (ℝ × ℝ)} {d : ℝ × ℝ → ℝ} (hd : Code primitives V d)
    {z : ℝ × ℝ} (hz : z ∈ V) : HasStrictFDerivAt d (fderiv ℝ d z) z := by
  obtain ⟨U,hU,hu,⟨L⟩⟩ := hd
  obtain ⟨_,_,h⟩ := L.derivative hU
  obtain ⟨W,hW,hw,⟨M⟩⟩ := (show Code primitives U d from ⟨U,hU,Subset.rfl,⟨L⟩⟩).diff
  obtain ⟨_,_,h'⟩ := M.derivative hW
  have hc : ContDiffAt ℝ 1 d z := contDiffAt_one_iff.mpr
    ⟨fderiv ℝ d,U,hU.mem_nhds (hu hz),fun x hx =>
      (h' x (hw hx)).continuousAt.continuousWithinAt,fun x hx => (h x hx).differentiableAt.hasFDerivAt⟩
  exact hc.hasStrictFDerivAt one_ne_zero

/-- It suffices to verify the residual equation along the continuous
transition and the nonzero transverse derivative there. Strict
differentiability gives uniqueness among nearby zeros. -/
theorem LocalCode.of_regular {p : Passage} {V : Set (ℝ × ℝ)} {d : ℝ × ℝ → ℝ}
    (hd : Code primitives V d) (ho : IsOpen V)
    (h : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 a, p.graph x y →
      (x,y) ∈ V ∧ d (x,y) = 0 ∧ fderiv ℝ d (x,y) (0,1) ≠ 0)
    (hg : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 a, p.graph x y →
      ∃ q : ℝ → ℝ, Tendsto q (𝓝 x) (𝓝 y) ∧ ∀ᶠ u in 𝓝 x, p.graph u (q u)) :
    LocalCode a p := by
  apply LocalCode.of_germ hd
  intro x hx y hy hp
  obtain ⟨hv,_,hn⟩ := h x hx y hy hp
  obtain ⟨q,hq,hg'⟩ := hg x hx y hy hp
  let D := fderiv ℝ d (x,y)
  have hn' : 0 < ‖D (0,1)‖ := norm_pos_iff.mpr hn
  have hgerm := (strict_at hd hv).isLittleO.def (half_pos hn')
  have tx : Tendsto Prod.fst (𝓝 (x,y)) (𝓝 x) := continuousAt_fst
  have ty : Tendsto Prod.snd (𝓝 (x,y)) (𝓝 y) := continuousAt_snd
  have tq : Tendsto (fun z : ℝ × ℝ => (z.1, q z.1)) (𝓝 (x,y)) (𝓝 (x,y)) :=
    tx.prodMk_nhds (hq.comp tx)
  filter_upwards [ho.eventually_mem hv,tx.eventually (isOpen_Ioo.eventually_mem hx),
    ty.eventually (isOpen_Ioo.eventually_mem hy),tx.eventually hg',
    (hq.comp tx).eventually (isOpen_Ioo.eventually_mem hy),
    (tendsto_id.prodMk_nhds tq).eventually hgerm] with z hz hx' hy' hp' hq' hlin
  refine ⟨hz,fun hh => (h _ hx' _ hy' hh).2.1,fun he => ?_⟩
  have hq0 : d (z.1,q z.1) = 0 := (h _ hx' _ hq' hp').2.1
  change ‖d z - d (z.1,q z.1) - D (z - (z.1,q z.1))‖ ≤
    ‖D (0,1)‖ / 2 * ‖z - (z.1,q z.1)‖ at hlin
  have hs : z - (z.1,q z.1) = (z.2 - q z.1) • ((0,1) : ℝ × ℝ) :=
    Prod.ext (by simp) (by simp)
  rw [he,hq0,sub_zero,zero_sub,norm_neg,hs,map_smul,norm_smul,norm_smul] at hlin
  have hu : ‖((0,1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  rw [hu,mul_one,mul_comm] at hlin
  have heq : z.2 = q z.1 := by
    by_contra ne
    exact (mul_lt_mul_of_pos_right (half_lt_self hn') (norm_pos_iff.mpr (sub_ne_zero.mpr ne))).not_ge hlin
  rw [heq]
  exact hp'

theorem LocalCode.forward {p : ℝ → ℝ} {U : Set ℝ} (hu : Ioo 0 a ⊆ U) (hp : Code primitives (Ioo 0 a) p) :
    LocalCode a (Passage.forward U p) := by
  refine ⟨(Ioo 0 a) ×ˢ (Ioo 0 a),fun z => p z.1 - z.2,
    isOpen_Ioo.prod isOpen_Ioo, ?_, fun x hx y hy => ?_⟩
  · exact (hp.comp Code.var.fst (fun _ hz => hz.1)).sub Code.var.snd
  rw [and_iff_right (show (x,y) ∈ (Ioo 0 a) ×ˢ (Ioo 0 a) from ⟨hx,hy⟩)]
  exact (and_iff_right (hu hx)).trans sub_eq_zero.symm

/-- Traversing a passage backwards needs a code only for the forward map. -/
theorem LocalCode.reverse {p : ℝ → ℝ} {U : Set ℝ} (hu : Ioo 0 a ⊆ U)
    (hp : Code primitives (Ioo 0 a) p) (hi : InjOn p U) :
    LocalCode a (Passage.reverse U p hi) := by
  refine ⟨(Ioo 0 a) ×ˢ (Ioo 0 a),fun z => p z.2 - z.1,
    isOpen_Ioo.prod isOpen_Ioo, ?_, fun x hx y hy => ?_⟩
  · exact (hp.comp Code.var.snd (fun _ hz => hz.2)).sub Code.var.fst
  rw [and_iff_right (show (x,y) ∈ (Ioo 0 a) ×ˢ (Ioo 0 a) from ⟨hx,hy⟩)]
  exact (and_iff_right (hu hy)).trans sub_eq_zero.symm

section
open Hilbert16.Assembly
variable {P Q Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Evaluate a listed graph on a pair of coded sections. The parameter
is fixed before the equations are assembled. -/
theorem listed_code {G : Hilbert16.Interior.Graph P Z Q} (hl : Listed primitives G) (p : P)
    {e : ℝ × ℝ → Ends} {U : Set (ℝ × ℝ)} (he : Code primitives U e)
    (hok : ∀ v ∈ U, G.admissible p (e v)) :
    Code primitives U (fun v => G.residual p (e v)) := by
  have harg := (Code.const p).pair he
  have hb : MapsTo (fun v => (p,e v)) U G.base.U := fun v hv => (hok v hv).1
  have hv := ((hl.value.widen (empty_subset primitives)).comp harg hb).apply G.read
  have ho := (hl.out.widen (empty_subset primitives)).comp harg hb
  exact (hl.endpoint.comp hv (fun v hv => (hok v hv).2)).sub ho

/-- A listed graph suffices if its residual vanishes on the actual
transition and its derivative in the output section coordinate is
nonzero along that transition. -/
theorem LocalCode.of_listed {G : Hilbert16.Interior.Graph P Z Q}
    (hl : Listed primitives G) (p : P) {R : Passage}
    {e : ℝ × ℝ → Ends} {U : Set (ℝ × ℝ)} (he : Code primitives U e)
    (ho : IsOpen U) (hok : ∀ v ∈ U, G.admissible p (e v))
    (h : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 a, R.graph x y →
      (x,y) ∈ U ∧ G.residual p (e (x,y)) = 0 ∧
        fderiv ℝ (fun z => G.residual p (e z)) (x,y) (0,1) ≠ 0)
    (hg : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 a, R.graph x y →
      ∃ q : ℝ → ℝ, Tendsto q (𝓝 x) (𝓝 y) ∧ ∀ᶠ u in 𝓝 x, R.graph u (q u)) :
    LocalCode a R :=
  LocalCode.of_regular (listed_code hl p he hok) ho h hg

end

/-- Restrict both ends. The same transit still realizes the passage
for all sufficiently small positive inputs. -/
def trim (a : ℝ) (p : Passage) : Passage where
  graph x y := x ∈ Ioo 0 a ∧ y ∈ Ioo 0 a ∧ p.graph x y
  unique u v := p.unique u.2.2 v.2.2

def trimmed {a : ℝ} (ha : 0 < a) {p : Passage} (h : p.Transit) : (trim a p).Transit where
  val := h.val
  small := h.small
  valid := (show ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 a from Ioo_mem_nhdsGT ha).and
    ((h.small.eventually (show ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 a from Ioo_mem_nhdsGT ha)).and h.valid)

def restrictAll (a : ℝ) (S : PassageSystem n) : PassageSystem n :=
  ⟨fun i => trim a (S.edge i), trim a S.last⟩

/-- The tuple equations consist of one residual per edge, including
the edge that returns to the first section. -/
theorem trim_finite (hc : ∀ i, LocalCode a (S.edge i)) (hl : LocalCode a S.last) :
    (restrictAll a S).isolated.Finite := by
  choose W d hw hd dh using hc
  obtain ⟨V,p,hv,hp,ph⟩ := hl
  let U : Set (Fin (n+1) → ℝ) := {x | (∀ i, x i ∈ Ioo 0 a) ∧
    (∀ i : Fin n, (x i.castSucc,x i.succ) ∈ W i) ∧ (x (Fin.last n), x 0) ∈ V}
  let f : (Fin (n+1) → ℝ) → (Fin n → ℝ) × ℝ :=
    fun x => (fun i => d i (x i.castSucc,x i.succ), p (x (Fin.last n),x 0))
  have cp (i : Fin (n+1)) : Code primitives U (fun x => x i) := Code.var.proj i
  have cf : Code primitives U f := by
    apply Code.pair
    · apply Code.pi
      exact fun i => (hd i).comp ((cp _).pair (cp _)) (fun x hx => hx.2.1 _)
    exact hp.comp ((cp _).pair (cp _)) (fun x hx => hx.2.2)
  apply (finite cf).subset
  rintro x ⟨hx,hi⟩
  have xu : ∀ i, x i ∈ Ioo 0 a := by
    intro i
    induction i using Fin.induction with
    | zero => exact hx.2.2.1
    | succ i ih => exact (hx.1 i).2.1
  have hh (i : Fin n) := (dh i _ (xu _) _ (xu _)).mp (hx.1 i).2.2
  have hk := (ph _ (xu _) _ (xu _)).mp hx.2.2.2
  refine ⟨⟨xu,fun i => (hh i).1,hk.1⟩,Prod.ext (funext fun i => (hh i).2) hk.2,?_⟩
  have ux : ∀ᶠ z in 𝓝 x, z ∈ U := by
    refine Eventually.and (eventually_all.mpr ?_) (Eventually.and (eventually_all.mpr ?_) ?_)
    · intro i
      exact (continuous_apply i).continuousAt.eventually (isOpen_Ioo.eventually_mem (xu i))
    · intro i
      exact ((continuous_apply i.castSucc).prodMk (continuous_apply i.succ)).continuousAt.eventually
        ((hw i).eventually_mem (hh i).1)
    exact ((continuous_apply (Fin.last n)).prodMk (continuous_apply 0)).continuousAt.eventually
      (hv.eventually_mem hk.1)
  filter_upwards [ux,eventually_nhdsWithin_iff.mp hi] with y hy hy' h
  by_contra ne
  apply hy' ne
  exact ⟨fun i => ⟨hy.1 _,hy.1 _, (dh i _ (hy.1 _) _ (hy.1 _)).mpr
    ⟨hy.2.1 i,congrFun (congrArg Prod.fst h) i⟩⟩,
    hy.1 _,hy.1 _, (ph _ (hy.1 _) _ (hy.1 _)).mpr ⟨hy.2.2,congrArg Prod.snd h⟩⟩

theorem presentation_of_code {E : Type*} [NormedAddCommGroup E] {f : Evolution E}
    {P : ℝ → ℝ} {b : ℝ} (s : AnalyticSection f P b)
    (T : ∀ i, (S.edge i).Transit) (L : S.last.Transit)
    (htime : ContinuousOn s.time (Ioo 0 b)) (he : P =ᶠ[𝓝[>] 0] circuit T L)
    (ha : 0 < a) (hc : ∀ i, LocalCode a (S.edge i)) (hl : LocalCode a S.last) :
    PassageSystem.Presentation f :=
  ⟨P,b,s,n,restrictAll a S,(fun i => trimmed ha (T i)),trimmed ha L,
    htime,he,trim_finite hc hl⟩

variable {E : Type*} [NormedAddCommGroup E] {f : Evolution E}

/-- The word may use auxiliary sections unknown to the predictor.
Its passage equations only need to hold locally. -/
def Word (f : Evolution E) : Prop :=
  ∃ (P : ℝ → ℝ) (b : ℝ) (s : AnalyticSection f P b)
    (n : ℕ) (S : PassageSystem n) (T : ∀ i, (S.edge i).Transit) (L : S.last.Transit),
    ContinuousOn s.time (Ioo 0 b) ∧ P =ᶠ[𝓝[>] 0] circuit T L ∧
      ∃ a > 0, (∀ i, LocalCode a (S.edge i)) ∧ LocalCode a S.last

theorem Word.presentation (h : Word f) : PassageSystem.Presentation f := by
  obtain ⟨_,_,s,_,_,T,L,htime,he,_,ha,hc,hl⟩ := h
  exact presentation_of_code s T L htime he ha hc hl

theorem Word.noSmall (h : Word f) : NoSmallIsolated f :=
  h.presentation.noSmall

theorem predictions {D : ℕ → Prop} {f b : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}
    (h : ChooseRay.Names D f b F) (hw : ∀ i, D i → Word (f i)) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ i, D i →
      ∀ᶠ n in atTop, Correct (f i).LS (f i).LAS (G i n) :=
  h.passage_predictions (fun i hi => (hw i hi).presentation)

open AlgebraicSeries AlgebraicSeries.Guess Euler.Net
/-- Exact Taylor coefficients suffice. A single realization of each
germ by a coded word supplies the needed geometric fact, even when the
algorithm chooses a different extension of the germ. -/
theorem germs {g : Isolates.Graph} {D : ℕ → Prop} {F : ℕ → ℂ → ℂ}
    (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (F e)))
    (hm : ∀ e, D e → Monodromic (F e))
    (hw : ∀ e, D e → ∃ (X : ℂ → ℂ) (b : Evolution ℂ),
      ODE.Realizes b X ∧ X =ᶠ[𝓝 0] F e ∧ Word b) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
      ∀ᶠ n in atTop, Correct (ODE.LS (F e)) (ODE.LAS (F e)) (G e n) := by
  refine predictions_for hg h hm ?_
  intro e he V hl hz _ _ heq
  obtain ⟨X,b,hb,hx,hw'⟩ := hw e he
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (heq.trans hx.symm)
  obtain ⟨ε,hε,hε'⟩ := hw'.noSmall
  refine ⟨min r ε,lt_min hr hε,fun C hc hs => hε' C ?_ (hs.trans
    (Metric.ball_subset_ball (min_le_right _ _)))⟩
  exact transfer_cycle (LocalFlow.realizes_lip hl hz) hb Metric.isOpen_ball
    (fun _ hy => hr' hy) hc (hs.trans (Metric.ball_subset_ball (min_le_left _ _)))

end
end Plane.Uniform.Coded

#print axioms Plane.Uniform.predictions
#print axioms Plane.Uniform.monodromic
#print axioms Plane.Uniform.table
#print axioms Plane.Uniform.isolated
#print axioms Plane.Uniform.asymptotic
#print axioms Plane.Uniform.isolated_germs
#print axioms Plane.Uniform.all_tables
#print axioms Plane.Uniform.rational
#print axioms Plane.Uniform.all_germs
#print axioms Plane.Uniform.unbounded_degree
#print axioms Plane.Uniform.annulus
#print axioms Plane.Uniform.Coded.finite
#print axioms Plane.Uniform.Coded.LocalCode.of_listed
#print axioms Plane.Uniform.Coded.trim_finite
#print axioms Plane.Uniform.Coded.Word.noSmall
#print axioms Plane.Uniform.Coded.predictions
#print axioms Plane.Uniform.Coded.germs

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  if env.header.moduleNames.contains `Challenge then
    throwError "The challenge must not be imported"
  for n in [``Plane.Uniform.predictions, ``Plane.Uniform.annulus,
      ``Plane.Uniform.monodromic, ``Plane.Uniform.table, ``Plane.Uniform.all_tables,
      ``Plane.Uniform.isolated, ``Plane.Uniform.asymptotic, ``Plane.Uniform.isolated_germs,
      ``Plane.Uniform.rational, ``Plane.Uniform.all_germs, ``Plane.Uniform.unbounded_degree,
      ``Plane.Uniform.Coded.primitives, ``Plane.Uniform.Coded.finite,
      ``Plane.Uniform.Coded.LocalCode, ``Plane.Uniform.Coded.LocalCode.of_germ,
      ``Plane.Uniform.Coded.strict_at, ``Plane.Uniform.Coded.LocalCode.of_regular,
      ``Plane.Uniform.Coded.LocalCode.forward, ``Plane.Uniform.Coded.LocalCode.reverse,
      ``Plane.Uniform.Coded.listed_code, ``Plane.Uniform.Coded.LocalCode.of_listed,
      ``Plane.Uniform.Coded.trim, ``Plane.Uniform.Coded.trimmed, ``Plane.Uniform.Coded.restrictAll,
      ``Plane.Uniform.Coded.trim_finite, ``Plane.Uniform.Coded.presentation_of_code,
      ``Plane.Uniform.Coded.Word, ``Plane.Uniform.Coded.Word.presentation,
      ``Plane.Uniform.Coded.Word.noSmall, ``Plane.Uniform.Coded.predictions,
      ``Plane.Uniform.Coded.germs] do
    for dep in ← collectAxioms n do
      unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
        throwError "Unexpected axiom {dep} in {n}"
  logInfo "Checked the polynomial applications and local coded passages with Gerko's proof."

/- Cover private lemmas and auxiliaries as well as the named results. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Plane).isPrefixOf mod || (`Scalar).isPrefixOf mod || (`Rates).isPrefixOf mod ||
        (`OAI).isPrefixOf mod do continue
    modules := modules + 1
    for name in data.constNames do
      let deps ← collectAxioms name
      for dep in deps do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "Unexpected axiom {dep} in {name} from {mod}"
      declarations := declarations + 1
  logInfo m!"Checked {declarations} declarations in {modules} companion modules and SingleFold modules"
