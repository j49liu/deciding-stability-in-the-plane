import Plane.Chord

/-!
# Crossing a rectangle in the slit disk

Consider the difference of two paths in radius and angle. If they
were disjoint, this difference would have a continuous argument on the
parameter rectangle. Starting at the positive real axis, its argument
has opposite signs at the two endpoints of the far edge. On that edge
the real part is negative, which excludes argument zero.
-/

namespace Plane.Monodromy
open Set Real Transverse

private theorem rectangle_log {D : ℝ × ℝ → ℂ} {T S : ℝ} (ht : 0 ≤ T) (hs : 0 ≤ S)
    (hc : ContinuousOn D (Icc 0 T ×ˢ Icc 0 S))
    (hn : ∀ p ∈ Icc 0 T ×ˢ Icc 0 S, D p ≠ 0)
    (h : 0 < (D (0,0)).re) (h' : (D (0,0)).im = 0) :
    ∃ L : ℝ × ℝ → ℂ, ContinuousOn L (Icc 0 T ×ˢ Icc 0 S) ∧
      (L (0,0)).im = 0 ∧ ∀ p ∈ Icc 0 T ×ˢ Icc 0 S, Complex.exp (L p) = D p := by
  let A := Icc 0 T ×ˢ Icc 0 S
  have hA : Convex ℝ A := (convex_Icc _ _).prod (convex_Icc _ _)
  have hp : ((0,0) : ℝ × ℝ) ∈ A := ⟨left_mem_Icc.mpr ht,left_mem_Icc.mpr hs⟩
  let := hA.contractibleSpace ⟨_,hp⟩
  let := hA.locallyPathConnectedSpace
  let F : C(A,ℂ) := ⟨fun q => D q.val,continuousOn_iff_continuous_domRestrict.mp hc⟩
  obtain ⟨g,⟨hg,he⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := ⟨_,hp⟩) (Complex.exp_log (hn _ hp)) (fun q => hn q.val q.property)
  classical
  let L (q : ℝ × ℝ) := if h : q ∈ A then g ⟨q,h⟩ else 0
  have hv (q : A) : L q.val = g q := by simp [L,q.property]
  have hL : ContinuousOn L A := continuousOn_iff_continuous_domRestrict.mpr
    (g.continuous.congr (fun q => (hv q).symm))
  refine ⟨L,hL,?_,fun q hq => by rw [hv ⟨q,hq⟩]; exact congrFun he ⟨q,hq⟩⟩
  rw [hv ⟨_,hp⟩,hg,Complex.log_im]
  exact Complex.arg_eq_zero_iff.mpr ⟨h.le,h'⟩

private theorem top_band {z : ℂ} (h : 0 ≤ (Complex.exp z).im) :
    z.im ≠ -(π/2) ∧ z.im ≠ 3*π/2 := by
  rw [Complex.exp_im] at h
  have hh := nonneg_of_mul_nonneg_right h (exp_pos z.re)
  constructor <;> intro e <;> rw [e] at hh <;>
    norm_num [sin_neg,show 3*π/2 = π/2+π by ring,neg_add_rev] at hh

private theorem bottom_band {z : ℂ} (h : (Complex.exp z).im ≤ 0) :
    z.im ≠ -(3*π/2) ∧ z.im ≠ π/2 := by
  rw [Complex.exp_im] at h
  have hh := nonpos_of_mul_nonpos_right h (exp_pos z.re)
  constructor <;> intro e <;> rw [e] at hh
  · rw [sin_neg,show 3*π/2 = π/2+π by ring,sin_add_pi,sin_pi_div_two] at hh
    norm_num at hh
  · norm_num at hh

private theorem not_small {z : ℂ} (h : (Complex.exp z).re < 0) :
    ¬ z.im ∈ Icc (-(π/2)) (π/2) := by
  rw [Complex.exp_re] at h
  exact fun hh => h.not_ge (mul_nonneg (exp_pos _).le (cos_nonneg_of_mem_Icc hh))

theorem cross {D : ℝ × ℝ → ℂ} {T S : ℝ} (ht : 0 ≤ T) (hs : 0 ≤ S)
    (hc : ContinuousOn D (Icc 0 T ×ˢ Icc 0 S))
    (start : 0 < (D (0,0)).re) (base : ∀ s ∈ Icc 0 T, 0 ≤ (D (s,0)).im)
    (left : ∀ t ∈ Icc 0 S, (D (0,t)).im ≤ 0)
    (right : ∀ t ∈ Icc 0 S, 0 ≤ (D (T,t)).im)
    (far : ∀ s ∈ Icc 0 T, (D (s,S)).re < 0) :
    ∃ s ∈ Icc 0 T, ∃ t ∈ Icc 0 S, D (s,t) = 0 := by
  by_contra! h
  have ht₀ := left_mem_Icc.mpr ht
  have ht₁ := right_mem_Icc.mpr ht
  have hs₀ := left_mem_Icc.mpr hs
  have hs₁ := right_mem_Icc.mpr hs
  obtain ⟨L,hL,hzero,he⟩ := rectangle_log ht hs hc
    (fun p hp => h _ hp.1 _ hp.2) start ((left _ hs₀).antisymm (base _ ht₀))
  let q (p : ℝ × ℝ) := (L p).im
  have hq : ContinuousOn q (Icc 0 T ×ˢ Icc 0 S) := Complex.continuous_im.comp_continuousOn hL
  have hhor (t : ℝ) (h : t ∈ Icc 0 S) : ContinuousOn (fun s => q (s,t)) (Icc 0 T) :=
    hq.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,h⟩)
  have hver (s : ℝ) (h : s ∈ Icc 0 T) : ContinuousOn (fun t => q (s,t)) (Icc 0 S) :=
    hq.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨h,ht⟩)
  have he₀ (s : ℝ) (h : s ∈ Icc 0 T) (t : ℝ) (h' : t ∈ Icc 0 S) :
      Complex.exp (L (s,t)) = D (s,t) := he _ ⟨h,h'⟩
  have hbase := interval_trap isPreconnected_Icc (hhor 0 hs₀) (fun s h =>
    top_band (z := L (s,0)) (by rw [he₀ s h 0 hs₀];exact base _ h))
    ⟨0,ht₀,show (L (0,0)).im ∈ _ by rw [hzero];constructor <;> linarith [pi_pos]⟩
  have hr := interval_trap isPreconnected_Icc (hver T ht₁) (fun t h =>
    top_band (z := L (T,t)) (by rw [he₀ T ht₁ t h];exact right _ h))
    ⟨0,hs₀,hbase _ ht₁⟩ S hs₁
  have hl := interval_trap isPreconnected_Icc (hver 0 ht₀) (fun t h =>
    bottom_band (z := L (0,t)) (by rw [he₀ 0 ht₀ t h];exact left _ h))
    ⟨0,hs₀,show (L (0,0)).im ∈ _ by rw [hzero];constructor <;> linarith [pi_pos]⟩ S hs₁
  have no (s : ℝ) (h : s ∈ Icc 0 T) : q (s,S) ∉ Icc (-(π/2)) (π/2) :=
    not_small (z := L (s,S)) (by rw [he₀ s h S hs₁];exact far _ h)
  have hneg : q (0,S) ≤ 0 := le_of_not_gt fun hp =>
    no _ ht₀ ⟨(by linarith [pi_pos] : -(π/2) ≤ 0).trans hp.le,hl.2.le⟩
  have hpos : 0 ≤ q (T,S) := le_of_not_gt fun hp =>
    no _ ht₁ ⟨hr.1.le,hp.le.trans (by linarith [pi_pos])⟩
  obtain ⟨s,hs',hh⟩ := intermediate_value_Icc ht (hhor _ hs₁)
    (show (0:ℝ) ∈ _ from ⟨hneg,hpos⟩)
  change q (s,S) = 0 at hh
  exact no s hs' (by rw [hh];constructor <;> linarith [pi_pos])

end Plane.Monodromy
