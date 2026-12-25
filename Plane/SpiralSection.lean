import Plane.Spiral

/-! # Strictly ordered returns for a general unit angular velocity -/
noncomputable section
namespace Plane.Spiral
open Euler Euler.Net Set Real Evolution
open Escape (coords)
open Cutoff (spin spin_return spin_norm)

variable {F : Pt → Pt} {f g : Evolution Pt} {z : Pt} {t : ℝ}
  (ha : Angular F) (hf : Traces f F) (hr : Reverses f g)
include ha hf

theorem from_ray {r : ℝ} (hx : 0 ≤ r) (ht : 0 ≤ t) (hl : f.live (axis r) t) :
    coords.symm (f.run (axis r) t) = spin ‖coords.symm (f.run (axis r) t)‖ t := by
  obtain ⟨u,hu,he⟩ := rotation ha hf ht hl
  rw [he,← coords_real,coords.symm_apply_apply,norm_mul,spin_norm hu.le,
    Complex.norm_real,Real.norm_of_nonneg hx,spin,spin,Complex.ofReal_mul]
  ring

theorem back {r : ℝ} (hx : 0 ≤ r) (hl : f.live (axis r) (2*π)) :
    f.run (axis r) (2*π) = axis (P f r) ∧ P f r = ‖coords.symm (f.run (axis r) (2*π))‖ := by
  have h := from_ray ha hf hx two_pi_pos.le hl
  rw [spin_return] at h
  have he := congrArg coords h
  rw [coords.apply_symm_apply,coords_real] at he
  have hp : P f r = ‖coords.symm (f.run (axis r) (2*π))‖ :=
    (congrArg norm he).trans (axis_norm (norm_nonneg _))
  exact ⟨he.trans (congrArg axis hp.symm),hp⟩

theorem visit (hl : f.live z (2*π)) :
    ∃ t ∈ Icc 0 (2*π), f.run z t = axis ‖f.run z t‖ := by
  let w := coords.symm z
  obtain ⟨t,ht,h⟩ : ∃ t ∈ Icc 0 (2*π), t+w.arg = 0 ∨ t+w.arg = 2*π := by
    rcases le_total w.arg 0 with hh|hh
    · exact ⟨-w.arg,⟨by linarith,by linarith [Complex.neg_pi_lt_arg w,pi_pos]⟩,
        .inl (by ring)⟩
    · exact ⟨2*π-w.arg,⟨by linarith [Complex.arg_le_pi w,pi_pos],by linarith⟩,.inr (by ring)⟩
  obtain ⟨u,hu,he⟩ := rotation ha hf ht.1 (live_mono hl ht)
  have hex : Complex.exp (t*Complex.I) * Complex.exp (w.arg*Complex.I) = 1 := by
    rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add]
    rcases h with h|h <;> simp [h,Complex.exp_two_pi_mul_I]
  have hv : coords.symm (f.run z t) = ↑(u*‖w‖) := by
    calc
      _ = ((u:ℂ)*Complex.exp (t*Complex.I)) *
          ((‖w‖:ℂ)*Complex.exp (w.arg*Complex.I)) := by rw [Complex.norm_mul_exp_arg_mul_I]; exact he
      _ = _ := by rw [mul_mul_mul_comm,hex,mul_one,Complex.ofReal_mul]
  have hh := congrArg coords hv
  rw [coords.apply_symm_apply,coords_real] at hh
  exact ⟨t,ht,by rw [hh,axis_norm (by positivity)]⟩

include hr
theorem ordered {x y : ℝ} (hx : 0 ≤ x) (hy : x < y)
    (h₁ : f.live (axis x) (2*π)) (h₂ : f.live (axis y) (2*π)) : P f x < P f y := by
  rw [(back ha hf hx h₁).2,(back ha hf (hx.trans hy.le) h₂).2]
  by_contra! hn
  let u (r t : ℝ) := coords.symm (f.run (axis r) t)
  let D (t : ℝ) := ‖u x t‖ - ‖u y t‖
  have hd : ContinuousOn D (Icc 0 (2*π)) :=
    (coords.symm.continuous.comp_continuousOn (continuous_run h₁)).norm.sub
      (coords.symm.continuous.comp_continuousOn (continuous_run h₂)).norm
  have h0 : D 0 ≤ 0 := by
    simp only [D,u,f.start,← coords_real,coords.symm_apply_apply,Complex.norm_real,
      Real.norm_of_nonneg hx,Real.norm_of_nonneg (hx.trans hy.le)]
    exact sub_nonpos.mpr hy.le
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc two_pi_pos.le hd
    (show (0:ℝ) ∈ Icc (D 0) (D (2*π)) from ⟨h0,sub_nonneg.mpr hn⟩)
  have eq : f.run (axis x) s = f.run (axis y) s := by
    apply coords.symm.injective
    rw [from_ray ha hf hx hs.1 (live_mono h₁ hs),
      from_ray ha hf (hx.trans hy.le) hs.1 (live_mono h₂ hs)]
    exact congrArg (fun r => spin r s) (sub_eq_zero.mp he)
  have hu := (hr.forward _ _ hs.1 (live_mono h₁ hs)).2.symm.trans
    ((congrArg (fun z => g.run z s) eq).trans (hr.forward _ _ hs.1 (live_mono h₂ hs)).2)
  exact hy.ne (congrFun hu 0)

theorem section_exists :
    ∃ a, Nonempty (Return.Section f (P f) a) := by
  obtain ⟨a,ha',h⟩ := f.small_for_finite_time (2*π) one_pos
  have hl (r : ℝ) (h₁ : r ∈ Ioo 0 a) : f.live (axis r) (2*π) :=
    (h _ (by rw [axis_norm h₁.1.le]; exact h₁.2) _ (right_mem_Icc.mpr two_pi_pos.le)).1
  have hg : Return.Germ (P f) a := by
    refine ⟨ha',fun r h₁ => norm_pos_iff.mpr (hr.nonzero
      (norm_pos_iff.mp (by rw [axis_norm h₁.1.le]; exact h₁.1)) two_pi_pos.le (hl r h₁)),
      fun x hx y hy hxy => ordered ha hf hr hx.1.le hxy (hl x hx) (hl y hy),?_⟩
    have hc : Continuous axis := by rw [show axis = fun x : ℝ => coords x from
      funext fun r => (coords_real r).symm]; fun_prop
    have hq : MapsTo (fun x => (axis x,2*π)) (Ioo 0 a)
        {p : Pt × ℝ | f.live p.1 p.2} := fun _ h => hl _ h
    have ht := f.continuous.norm.comp (hc.prodMk (continuous_const (y := 2*π))).continuousOn hq
    exact ht
  refine ⟨a,⟨⟨hg,axis,fun _ h => axis_norm h.le,fun _ => 2*π,
    ⟨_,two_pi_pos,fun _ _ => le_rfl⟩,fun r h₁ =>
      ⟨hl r h₁,(back ha hf h₁.1.le (hl r h₁)).1⟩,?_,?_⟩⟩⟩
  · intro ε he
    obtain ⟨δ,hd,hδ⟩ := f.small_for_finite_time (2*π) he
    exact ⟨δ,hd,fun r hx => hδ _ (by rw [axis_norm hx.1.le]; exact hx.2)⟩
  · intro ε he
    obtain ⟨δ,hd,hδ⟩ := f.small_for_finite_time (2*π) he
    refine ⟨δ,hd,fun z hz hz' => ?_⟩
    obtain ⟨t,ht,hu⟩ := visit ha hf (hδ z hz' _ (right_mem_Icc.mpr two_pi_pos.le)).1
    exact ⟨t,ht.1,fun s hs => hδ z hz' s ⟨hs.1,hs.2.trans ht.2⟩,_,⟨norm_pos_iff.mpr
      (hr.nonzero (norm_pos_iff.mp hz) ht.1 (hδ z hz' _ ht).1),(hδ z hz' t ht).2⟩,hu⟩

end Plane.Spiral
