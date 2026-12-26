import Plane.MonodromyShrink

/-! # Continuous polar coordinates from departure to first return -/

noncomputable section
namespace Plane.Monodromy
open Evolution Slit Set Filter Topology Real
open scoped ComplexConjugate

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {v x y : ℂ} {a r s t T : ℝ}

def height (v : ℂ) (γ : ℝ → ℂ) (t : ℝ) :=
  if t = 0 then -π else (γ t * (-conj v)).arg

lemma band (v : ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    height v γ t ∈ Icc (-π) π := by
  unfold height
  split
  · exact left_mem_Icc.mpr (by linarith [pi_pos])
  · exact ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩

lemma height_eq {γ δ : ℝ → ℂ} (hv : ‖v‖ = 1)
    (hs : γ s ≠ 0) (ht : δ t ≠ 0)
    (he : height v γ s = height v δ t) (hn : ‖γ s‖ = ‖δ t‖) :
    (s = 0 ∧ t = 0) ∨ (s ≠ 0 ∧ t ≠ 0 ∧ γ s = δ t) := by
  unfold height at he
  split at he <;> split at he
  · exact .inl ⟨by assumption,by assumption⟩
  · exact False.elim ((Complex.neg_pi_lt_arg _).ne he)
  · exact False.elim ((Complex.neg_pi_lt_arg _).ne' he)
  · refine .inr ⟨by assumption,by assumption,?_⟩
    have hne : -conj v ≠ 0 := by simp [unit_ne hv]
    have h := (Complex.arg_eq_arg_iff (mul_ne_zero hs hne) (mul_ne_zero ht hne)).mp he
    have hh := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (mul_ne_zero ht hne))
    rw [show ‖γ s * -conj v‖ = ‖δ t * -conj v‖ by rw [norm_mul,norm_mul,hn],
      div_self hh,one_mul] at h
    exact mul_right_cancel₀ hne h

lemma ray_coords (hv : ‖v‖ = 1) (h : 0 < r) : (pt v r * conj v).arg = 0 ∧
    pt v r * conj v ∈ Complex.slitPlane ∧ (pt v r * (-conj v)).arg = π := by
  have hh : pt v r * conj v = r := Complex.ext (coordinates hv _).1 (coordinates hv _).2
  rw [mul_neg,hh]
  simp [Complex.arg_ofReal_of_nonneg h.le,Complex.mem_slitPlane_iff,Complex.arg_eq_pi_iff,h]

lemma top_height (D : Data f F v a T r) : height v (f.run (pt v a)) T = π := by
  rw [height,ite_eq_right D.pos.ne',D.hit]
  exact (ray_coords D.unit D.target).2.2

theorem height_continuous (hr : f.Reverses b) (hd : f.Solves F) (hv : ‖v‖ = 1)
    (ha : 0 < a) (hl : f.live (pt v a) T)
    (hs : 0 < Cycle.speed F v (pt v a))
    (hm : ∀ t ∈ Ioo 0 T, ¬ On v (f.run (pt v a) t))
    (he : On v (f.run (pt v a) T) → 0 < Cycle.speed F v (f.run (pt v a) T)) :
    ContinuousOn (height v (f.run (pt v a))) (Icc 0 T) := by
  let γ := f.run (pt v a)
  have hc (s : ℝ) (h : s ∈ Icc 0 T) : ContinuousAt γ s :=
    (hd _ _ h.1 (live_mono hl h)).continuousAt
  have h₀ : γ 0 = pt v a := f.start _
  intro t ht
  rcases ht.1.eq_or_lt with h|hp
  · subst t
    have hside := side_change (v := v) hd le_rfl (f.initial (pt v a))
      (by rw [f.start];exact (coordinates hv _).2) (by rwa [f.start])
    have hx : γ 0 * conj v ∈ Complex.slitPlane := by rw [h₀];exact (ray_coords hv ha).2.1
    have harg : ContinuousAt (fun s => (γ s * conj v).arg - π) 0 :=
      ((Complex.continuousAt_arg hx).comp (f := fun s => γ s * conj v) ((hc _ ht).mul continuousAt_const)).sub
        continuousAt_const
    have heq : height v γ 0 = (γ 0 * conj v).arg - π := by
      rw [height,ite_eq_left rfl,h₀,(ray_coords hv ha).1,zero_sub]
    refine harg.continuousWithinAt.congr_of_eventuallyEq ?_ heq
    filter_upwards [self_mem_nhdsWithin,hside.filter_mono nhdsWithin_le_nhds] with s hs hs'
    rcases hs.1.eq_or_lt with h|hp
    · exact h ▸ heq
    rw [height,ite_eq_right hp.ne',mul_neg]
    exact Complex.arg_neg_eq_arg_sub_pi_of_im_pos (hs'.2 hp)
  by_cases hh : On v (γ t)
  · have htT := ht.2.eq_or_lt.resolve_right fun h' => hm t ⟨hp,h'⟩ hh
    subst t
    obtain ⟨u,hu,hu'⟩ := hh
    have hside := side_change (v := v) hd hp.le hl (by
      change side v (γ T) = 0
      rw [hu'];exact (coordinates hv _).2) (he ⟨_,hu,hu'⟩)
    have hx : γ T * conj v ∈ Complex.slitPlane := by rw [hu'];exact (ray_coords hv hu).2.1
    have harg : ContinuousAt (fun s => (γ s * conj v).arg + π) T :=
      ((Complex.continuousAt_arg hx).comp (f := fun s => γ s * conj v) ((hc _ ht).mul continuousAt_const)).add
        continuousAt_const
    have heq : height v γ T = (γ T * conj v).arg + π := by
      rw [height,ite_eq_right hp.ne',hu',(ray_coords hv hu).1,(ray_coords hv hu).2.2,zero_add]
    refine harg.continuousWithinAt.congr_of_eventuallyEq ?_ heq
    filter_upwards [self_mem_nhdsWithin,hside.filter_mono nhdsWithin_le_nhds,
      (lt_mem_nhds hp : ∀ᶠ s in 𝓝 T, 0 < s).filter_mono nhdsWithin_le_nhds] with s hs hs' hp'
    rcases hs.2.eq_or_lt with h|h
    · exact h.symm ▸ heq
    rw [height,ite_eq_right hp'.ne',mul_neg]
    exact Complex.arg_neg_eq_arg_add_pi_of_im_neg (hs'.1 h)
  have hn : γ t ≠ 0 := hr.nonzero (norm_pos_iff.mp
    (ha.trans_eq (norm_pt hv ha.le).symm)) hp.le (live_mono hl ht)
  have harg : ContinuousAt (fun s => (γ s * (-conj v)).arg) t :=
    (Complex.continuousAt_arg (slit hv hn hh)).comp (f := fun s => γ s * (-conj v)) ((hc _ ht).mul continuousAt_const)
  apply ContinuousAt.continuousWithinAt
  exact harg.congr_of_eventuallyEq ((eventually_ne_nhds hp.ne').mono fun s hs =>
    by rw [height,ite_eq_right hs])

end Plane.Monodromy
