import Plane.FlowLocal

/-!
# Characteristic tails and directed circuits

A continuous planar direction that fails to converge has arbitrarily
late visits to one of two separating rays. This gives the limiting-ray
argument for directed Jordan curves without choosing a global argument
function or invoking polar coordinates at a pole.
-/

open Set Filter Metric Topology Complex
open scoped ComplexConjugate

namespace Plane.Evolution

private theorem line_rays {d z : ℂ} (hd : d ≠ 0) (hz : ‖z‖ = 1)
    (h : (conj d * z).re = 0) :
    z = (‖d‖ : ℂ) * I / conj d ∨ z = (- (‖d‖ : ℂ)) * I / conj d := by
  have hn : ‖conj d * z‖ = ‖d‖ := by rw [norm_mul,norm_conj,hz,mul_one]
  have hi : (conj d * z).im ^ 2 = ‖d‖ ^ 2 := by
    have he := congrArg (fun r : ℝ => r ^ 2) hn
    simp only [Complex.sq_norm,Complex.normSq_apply,h] at he ⊢
    nlinarith
  have hc : conj d ≠ 0 := by simpa using hd
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with hpos | hneg
  · left
    rw [eq_div_iff hc, mul_comm z, ← Complex.re_add_im (conj d * z),h,hpos]
    simp
  · right
    rw [eq_div_iff hc, mul_comm z, ← Complex.re_add_im (conj d * z),h,hneg]
    simp

private theorem separate_units {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : u ≠ v) : 0 < (conj (u-v) * u).re ∧ (conj (u-v) * v).re < 0 := by
  have hh := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have he := congrArg (fun r : ℝ => r ^ 2) (hu.trans hv.symm)
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hh he
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
  constructor <;> nlinarith

/-- A ray that recurs on a directed Jordan tail must eventually contain
that tail. In applications this hypothesis comes from transversality
and the alternating crossing orientations on a Jordan curve, or from
uniqueness on an invariant ray. -/
def RayTest (γ : ℝ → ℂ) : Prop :=
  ∀ w : ℂ, (∃ᶠ t in atTop, γ t = w) → ∀ᶠ t in atTop, γ t = w

theorem RayTest.converges {γ : ℝ → ℂ} (h : RayTest γ)
    (hc : ContinuousOn γ (Ici 0)) (hunit : ∀ t, 0 ≤ t → ‖γ t‖ = 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ Tendsto γ atTop (𝓝 w) := by
  have hmem : ∀ᶠ t in atTop, γ t ∈ sphere 0 1 :=
    (eventually_ge_atTop (0:ℝ)).mono fun t ht => mem_sphere_zero_iff_norm.mpr (hunit t ht)
  have hk := isCompact_sphere (0:ℂ) 1
  by_cases hr : ∃ w, ∃ᶠ t in atTop, γ t = w
  · obtain ⟨w,hw⟩ := hr
    obtain ⟨t,ht,ht'⟩ := frequently_atTop.mp hw 0
    exact ⟨w,ht' ▸ hunit t ht,tendsto_const_nhds.congr' ((h w hw).mono fun _ he => he.symm)⟩
  have havoid (w : ℂ) : ∀ᶠ t in atTop, γ t ≠ w :=
    not_frequently.mp fun hh => hr ⟨w,hh⟩
  obtain ⟨v,hv,hacc⟩ := hk.exists_mapClusterPt_of_frequently hmem.frequently
  have hv' := mem_sphere_zero_iff_norm.mp hv
  refine ⟨v,hv',hk.tendsto_nhds_of_unique_mapClusterPt hmem ?_⟩
  intro u hu hu'
  by_contra hne
  obtain ⟨hpos,hneg⟩ := separate_units (mem_sphere_zero_iff_norm.mp hu) hv' hne
  let d := u-v
  let q := fun z : ℂ => (conj d * z).re
  have hq : Continuous q := by unfold q; fun_prop
  have hlow : ∃ᶠ t in atTop, q (γ t) < 0 :=
    hacc.frequently ((isOpen_lt hq continuous_const).mem_nhds hneg)
  have hhigh : ∃ᶠ t in atTop, 0 < q (γ t) :=
    hu'.frequently ((isOpen_lt continuous_const hq).mem_nhds hpos)
  have hno : ∀ᶠ t in atTop, q (γ t) ≠ 0 := by
    filter_upwards [havoid ((‖d‖ : ℂ) * I / conj d),havoid ((- (‖d‖ : ℂ)) * I / conj d),
      eventually_ge_atTop (0 : ℝ)] with t ht ht' ht0
    exact fun he => (line_rays (sub_ne_zero.mpr hne) (hunit _ ht0) he).elim ht ht'
  obtain ⟨a,ha⟩ := eventually_atTop.mp hno
  obtain ⟨s,hs,hs'⟩ := frequently_atTop.mp hlow (max a 0)
  obtain ⟨t,ht,ht'⟩ := frequently_atTop.mp hhigh s
  have hsub : Icc s t ⊆ Ici 0 := fun _ hm => (max_le_iff.mp hs).2.trans hm.1
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc ht (hq.comp_continuousOn (hc.mono hsub))
    (show (0 : ℝ) ∈ _ from ⟨hs'.le,ht'.le⟩)
  exact ha r ((max_le_iff.mp hs).1.trans hr.1) hr'


variable {f b : Evolution ℂ}

noncomputable def Directions (f : Evolution ℂ) (x : ℂ) :=
  fun t => ‖f.run x t‖⁻¹ • f.run x t

def HasDirection (f : Evolution ℂ) (x : ℂ) : Prop :=
  ∃ w : ℂ, ‖w‖ = 1 ∧ Tendsto (f.Directions x) atTop (𝓝 w)

theorem Reverses.direction_of_rayTest (hr : Reverses f b)
    (hf : f.ForwardComplete) {x : ℂ} (hx : x ≠ 0)
    (ht : RayTest (f.Directions x)) : f.HasDirection x := by
  have hn (t : ℝ) (ht : 0 ≤ t) : ‖f.run x t‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (hr.nonzero hx ht (hf _ _ ht))
  have hc : ContinuousOn (f.run x) (Ici 0) :=
    f.continuous.comp (f := fun t => (x,t))
      (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => hf _ _ ht)
  apply ht.converges ((hc.norm.inv₀ hn).smul hc)
  intro t ht
  rw [Directions,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (hn _ ht)]

/-- The two direction tests of the polynomial class. -/
structure PoleTests (f b : Evolution ℂ) : Prop where
  outgoing : ∀ x, x ≠ 0 → b.Attracted x → ¬ b.HasDirection x
  incoming : ∀ x, x ≠ 0 → f.Escapes x → ¬ f.HasDirection x

/-- Only the specified incident tails of a directed Jordan circuit
are needed. Each tail obeys the fixed-ray test. -/
structure CircuitRays (f b : Evolution ℂ) : Prop where
  zero : ∀ x, x ≠ 0 → f.Attracted x → b.Attracted x → RayTest (b.Directions x)
  infinity : ∀ x, x ≠ 0 → f.Escapes x → b.Escapes x → RayTest (f.Directions x)
  opposite : ∀ x y, x ≠ 0 → y ≠ 0 → f.Inward b x → b.Inward f y →
    RayTest (b.Directions y)

theorem PoleTests.noCircuit (h : PoleTests f b) (hr : Reverses f b)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete) (hj : CircuitRays f b) :
    NoCircuit f b where
  zero x hx ha he := h.outgoing x hx he
    (hr.symm.direction_of_rayTest hb hx (hj.zero x hx ha he))
  infinity x hx ha he := h.incoming x hx ha
    (hr.direction_of_rayTest hf hx (hj.infinity x hx ha he))
  opposite x y hx hy hi ho := h.outgoing y hy ho.1
    (hr.symm.direction_of_rayTest hb hy (hj.opposite x y hx hy hi ho))

theorem Reverses.ls_iff_no_outgoing (hr : Reverses f b)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete) (hs : b.OrderedSections f)
    (ha : ∃ δ : ℝ, 0 < δ ∧ ∀ x, ‖x‖ < δ → f.Attracted x)
    (hj : ∀ x, x ≠ 0 → f.Attracted x → b.Attracted x → RayTest (b.Directions x)) :
    f.LS ↔ ∀ x, x ≠ 0 → b.Attracted x → ¬ b.HasDirection x := by
  refine ⟨fun hl _ hx he _ => hr.unstable_of_backward_attraction hx he hl,?_⟩
  intro hn
  by_contra hu
  obtain ⟨x,hx,hf',hb'⟩ := hr.homoclinic_of_local_attraction hf hb hs ha hu
  exact hn x hx hb' (hr.symm.direction_of_rayTest hb hx (hj x hx hf' hb'))

theorem Reverses.gas_pole_tests (hr : Reverses f b) (hg : f.GAS) :
    PoleTests f b where
  outgoing _ hx h _ := hr.unstable_of_backward_attraction hx h hg.1
  incoming x _ h _ := by
    obtain ⟨_,ht,ht'⟩ := (((hg.2 x).small zero_lt_one).and (h.large 1)).exists
    exact not_lt_of_ge ht.le ht'

theorem Reverses.polynomial_orientation (hr : Reverses f b)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hs : f.OrderedSections b) (ht : b.OrderedSections f)
    (hj : CircuitRays f b) (ha : f.Acyclic) :
    f.GAS ↔ PoleTests f b ∧ ∃ n : ℕ, f.Enters 1 1 (n+1) := by
  refine ⟨fun hg => ⟨hr.gas_pole_tests hg,gas_enters_unit hg⟩,?_⟩
  rintro ⟨h,he⟩
  exact (hr.orientation_of_sections hf hb (h.noCircuit hr hf hb hj) hs ht ha).mpr he

end Plane.Evolution
