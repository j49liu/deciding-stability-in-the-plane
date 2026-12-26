import Plane.FocalTurn

/-! # The first nonvanishing focal quantity determines the return displacement -/
noncomputable section
namespace Plane.Focal
open Return Return.Rotation Filter Real Topology Finset Asymptotics

variable {α : Type} {A : Subalgebra ℚ (α → ℝ)} {F : ℕ → Vector α}
    {V : ℕ → Scalar α} {c : ℕ → α → ℝ} {a : α}
    {f : ℂ → ℂ} {h : Return.Rotation.Field f} {n : ℕ}

theorem Recursion.leading (q : Recursion A F V c) (hf : Taylor F a f)
    (hz : ∀ i < n, c i a = 0) :
    Tendsto (fun z => fderiv ℝ (partialSum V n a) z (f z) / ‖z‖^(n+2)) (𝓝[≠] 0)
      (𝓝 (c n a)) := by
  have hn : Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 0) := by
    simpa using continuous_norm.tendsto (0:ℂ)
  have hz' (z : ℂ) : ∑ i ∈ range n, c i a * ‖z‖^(i+2) = 0 :=
    sum_eq_zero fun i hi => by rw [hz _ (mem_range.mp hi),zero_mul]
  have he := ((q.estimate hf n).trans_isLittleO
    ((isLittleO_pow_pow (show n+2 < n+3 by omega)).comp_tendsto hn)).tendsto_div_nhds_zero
  have hr := (he.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).add_const (c n a)
  rw [zero_add] at hr
  refine hr.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z h0
  have hx : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  dsimp only [Function.comp_apply]
  rw [sum_range_succ,hz',zero_add,sub_div,mul_div_cancel_right₀ _ (pow_ne_zero _ hx)]
  ring

theorem Recursion.increment (q : Recursion A F V c) (hf : Taylor F a f)
    (m : MapData h) (hz : ∀ i < n, c i a = 0) :
    Tendsto (fun r : ℝ => (partialSum V n a (m.P r) - partialSum V n a r) / r^(n+2))
      (𝓝[>] 0) (𝓝 (2*π*c n a)) := by
  obtain ⟨t,ht⟩ := angular_mean m (q.diff n a)
  have hb := ht.mono fun _ hh => hh.1
  have hp := path_small h (t := t) hb
  have hi : Tendsto (fun r => (f (path h r (t r)) / path h r (t r)).im) (𝓝[>] 0) (𝓝 1) :=
    Complex.continuous_im.continuousAt.tendsto.comp (h.ratio_limit.comp hp)
  have hs := ((((q.leading hf hz).comp hp).mul ((path_ratio h hb).pow (n+2))).div hi
    one_ne_zero).const_mul (2*π)
  rw [one_pow,mul_one,div_one] at hs
  refine hs.congr' ?_
  filter_upwards [ht,(tendsto_nhdsWithin_iff.mp hp).2,self_mem_nhdsWithin] with r hr hx h0
  have hp' : 0 < r := h0
  have hy : ‖path h r (t r)‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [Pi.div_apply,Function.comp_apply]
  rw [hr.2,div_pow]
  field_simp

private def factorSum (V : ℕ → Scalar α) (a : α) (n : ℕ) (x r : ℝ) :=
  ∑ i ∈ range (n+1), V i a 1 * r^i * ∑ k ∈ range (i+2), x^k

private theorem factor_identity (q : Recursion A F V c) (a : α) (n : ℕ) (x r : ℝ) :
    factorSum V a n x r * (x*r - r) * r =
      partialSum V n a ↑(x*r) - partialSum V n a ↑r := by
  have hv (u : ℝ) (i : ℕ) : V i a ↑u = u^(i+2) * V i a 1 := by
    simpa using (q.form i).homogeneous a u 1
  unfold factorSum partialSum
  rw [Finset.sum_mul,Finset.sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [hv,hv,mul_pow,show x*r-r = (x-1)*r by ring]
  have hh := geom_sum₂_mul x 1 (i+2)
  simp only [one_pow,mul_one] at hh
  linear_combination V i a 1 * r^(i+2) * hh

private theorem factor_limit (q : Recursion A F V c) (a : α) (n : ℕ) (m : MapData h) :
    Tendsto (fun r => factorSum V a n (m.P r / r) r) (𝓝[>] 0) (𝓝 2) := by
  have hc : Continuous (fun x : ℝ × ℝ => factorSum V a n x.1 x.2) := by
    unfold factorSum
    fun_prop
  have hf : factorSum V a n 1 0 = 2 := by
    rw [factorSum,sum_range_succ']
    simp [q.base,rad]
  rw [← hf]
  exact hc.continuousAt.tendsto.comp ((return_ratio m).prodMk_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds))

/-- The leading return displacement is π times the focal quantity, one
degree below the corresponding term of the Lyapunov derivative. -/
theorem Recursion.displacement (q : Recursion A F V c) (hf : Taylor F a f)
    (m : MapData h) (hz : ∀ i < n, c i a = 0) :
    Tendsto (fun r => (m.P r - r) / r^(n+1)) (𝓝[>] 0) (𝓝 (π*c n a)) := by
  have hd := factor_limit q a n m
  have he := (q.increment hf m hz).div hd (by norm_num)
  rw [show 2*π*c n a / 2 = π*c n a by ring] at he
  refine he.congr' ?_
  filter_upwards [hd.eventually_ne (show (2:ℝ) ≠ 0 by norm_num),self_mem_nhdsWithin] with r hr hr'
  have hp : 0 < r := hr'
  have hh := factor_identity q a n (m.P r / r) r
  rw [div_mul_cancel₀ _ hp.ne'] at hh
  simp only [Pi.div_apply]
  rw [← hh,show n+2 = (n+1)+1 by omega,pow_succ]
  field_simp

end Plane.Focal
