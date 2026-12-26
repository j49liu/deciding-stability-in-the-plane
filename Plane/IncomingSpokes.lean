import Plane.LocalAttraction

/-!
# Extending a pair of disjoint tails to infinity

Cut both tails at their last visits to the same circle. Outside the
circle continue each along its own radius. The extended curves are
simple and disjoint, and inside the open disk they still solve the ODE.
-/

noncomputable section
namespace Plane.Transverse.Incoming
open Plane.Evolution Set Filter Topology

structure Tail (γ : ℝ → ℂ) (R T : ℝ) : Prop where
  pos : 0 < R
  start : 0 ≤ T
  circle : ‖γ T‖ = R
  bound : ∀ t, T ≤ t → ‖γ t‖ ≤ R
  nonzero : ∀ t, T ≤ t → γ t ≠ 0
  injective : InjOn γ (Ici T)
  continuous : ContinuousOn γ (Ici T)
  limit : Tendsto γ atTop (𝓝 0)

variable {f b : Evolution ℂ} {x : ℂ} {γ δ : ℝ → ℂ} {R T U : ℝ}

theorem cut (hr : Reverses f b) (hx : x ≠ 0) (ha : f.Attracted x)
    (hp : 0 < R) (hR : R ≤ ‖x‖) : ∃ T, Tail (f.run x) R T := by
  have hc : ContinuousOn (f.run x) (Ici 0) :=
    f.continuous.comp (f := fun t => (x,t))
      (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ha.1 _ ht)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha.small hp)
  have hit (s : ℝ) (hs : 0 ≤ s) (hs' : R ≤ ‖f.run x s‖) :
      ∃ t ∈ Icc s N, ‖f.run x t‖ = R := by
    have hsn : s ≤ N := le_of_not_gt fun h => (hN s h.le).not_ge hs'
    exact intermediate_value_Icc' hsn (hc.norm.mono (Icc_subset_Ici_self.trans
      (Ici_subset_Ici.mpr hs))) (show R ∈ _ from ⟨(hN N le_rfl).le,hs'⟩)
  let S := Icc 0 N ∩ (fun t => ‖f.run x t‖) ⁻¹' {R}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((hc.norm.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  obtain ⟨w,hw,hw'⟩ := hit 0 le_rfl (by rwa [f.start])
  obtain ⟨T,hT,hmax⟩ := hS.exists_isMaxOn ⟨w,hw,hw'⟩ continuousOn_id
  refine ⟨T,hp,hT.1.1,hT.2,?_,fun t ht => hr.nonzero hx (hT.1.1.trans ht)
    (ha.1 _ (hT.1.1.trans ht)),?_,hc.mono (Ici_subset_Ici.mpr hT.1.1),ha.2⟩
  · intro s hs
    by_contra! he
    have hs0 := hT.1.1.trans hs
    obtain ⟨t,ht,ht'⟩ := hit _ hs0 he.le
    have hle : t ≤ T := hmax (show t ∈ S from ⟨⟨hs0.trans ht.1,ht.2⟩,ht'⟩)
    have he' := hs.antisymm (ht.1.trans hle)
    exact he.ne (he' ▸ (show R = ‖f.run x T‖ from (show ‖f.run x T‖ = R from hT.2).symm))
  · intro s hs t ht he
    have hs0 := hT.1.1.trans hs
    have ht0 := hT.1.1.trans ht
    rcases lt_trichotomy s t with h|h|h
    · exact ((hr.returns_of_twice hs0 h (ha.1 t ht0) he).not_attracted hx ha).elim
    · exact h
    · exact ((hr.returns_of_twice ht0 h (ha.1 s hs0) he.symm).not_attracted hx ha).elim

def factor (T t : ℝ) := 1 + (max T t - t)
def extend (γ : ℝ → ℂ) (T t : ℝ) := factor T t • γ (max T t)

lemma positive (T t : ℝ) : 0 < factor T t :=
  add_pos_of_pos_of_nonneg one_pos (sub_nonneg.mpr (le_max_right ..))

lemma past {t : ℝ} (ht : T ≤ t) : extend γ T t = γ t := by
  simp [extend,factor,max_eq_right ht]

namespace Tail

variable (h : Tail γ R T) (h' : Tail δ R U)
include h

theorem cont : Continuous (extend γ T) := by
  have hc := h.continuous.comp_continuous (f := fun t => max T t)
    (by fun_prop) (fun t => mem_Ici.mpr (le_max_left ..))
  exact (show Continuous (factor T) by unfold factor;fun_prop).smul hc

theorem small : Tendsto (extend γ T) atTop (𝓝 0) :=
  h.limit.congr' ((eventually_ge_atTop T).mono fun _ ht => (past ht).symm)

theorem zero (t : ℝ) : extend γ T t ≠ 0 :=
  smul_ne_zero (positive T t).ne' (h.nonzero _ (le_max_left ..))

theorem outside {t : ℝ} (ht : t ≤ T) : ‖extend γ T t‖ = factor T t * R := by
  rw [extend,norm_smul,Real.norm_eq_abs,abs_of_pos (positive T t),max_eq_left ht,h.circle]

theorem large : Tendsto (fun t => ‖extend γ T t‖) atBot atTop := by
  have hl := (tendsto_atTop_add_const_left _ (1+T) tendsto_neg_atBot_atTop).atTop_mul_const h.pos
  refine hl.congr' ?_
  filter_upwards [eventually_le_atBot T] with t ht
  rw [h.outside ht,factor,max_eq_left ht]
  ring

theorem after {t : ℝ} (ht : ‖extend γ T t‖ < R) : T < t := by
  by_contra! he
  rw [h.outside he,factor,max_eq_left he] at ht
  exact ht.not_ge (le_mul_of_one_le_left h.pos.le (le_add_of_nonneg_right (sub_nonneg.mpr he)))

theorem solve {F : ℂ → ℂ} (hd : ∀ t, 0 ≤ t → HasDerivAt γ (F (γ t)) t)
    (t : ℝ) (ht : ‖extend γ T t‖ < R) :
    HasDerivAt (extend γ T) (F (extend γ T t)) t := by
  have he := h.after ht
  rw [past he.le]
  exact (hd t (h.start.trans he.le)).congr_of_eventuallyEq
    ((lt_mem_nhds he : ∀ᶠ s in 𝓝 t, T < s).mono fun _ hs => past hs.le)

include h' in
theorem factor_le {s t : ℝ} (he : extend γ T s = extend δ U t) :
    factor T s ≤ factor U t := by
  rcases le_total T s with hle|hle
  · simp only [factor,max_eq_right hle,sub_self,add_zero]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (le_max_right ..))
  apply le_of_mul_le_mul_right _ h.pos
  rw [← h.outside hle,he,extend,norm_smul,Real.norm_eq_abs,abs_of_pos (positive U t)]
  exact mul_le_mul_of_nonneg_left (h'.bound _ (le_max_left ..)) (positive U t).le

include h' in
theorem equal {s t : ℝ} (he : extend γ T s = extend δ U t) :
    γ (max T s) = δ (max U t) := by
  have ha := (h.factor_le h' he).antisymm (h'.factor_le h he.symm)
  rw [extend,extend,ha] at he
  simpa only [inv_smul_smul₀ (positive U t).ne'] using congrArg (fun z => (factor U t)⁻¹ • z) he

theorem simple : Function.Injective (extend γ T) := by
  intro s t he
  have ha := (h.factor_le h he).antisymm (h.factor_le h he.symm)
  have hm := h.injective (mem_Ici.mpr (le_max_left ..)) (mem_Ici.mpr (le_max_left ..))
    (h.equal h he)
  unfold factor at ha
  linarith

end Tail
end Plane.Transverse.Incoming
