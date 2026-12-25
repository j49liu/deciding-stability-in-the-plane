import Plane.CrossTime

/-! # All returns occur on circular orbits -/
noncomputable section
namespace Plane.Cross
open Plane.Radial Plane.ODE Real Set Filter Topology

def Returns (A : ℝ → ℝ) (z : ℂ) :=
  ∃ X, Solves (field A) z X ∧ ∃ t : ℝ, 0 < t ∧ X t = z

variable {A : ℝ → ℝ}

theorem rotates {z : ℂ} (hz : A (‖z‖^2) = 0) :
    Solves (field A) z (fun t => z * Complex.exp (t * Complex.I)) := by
  obtain ⟨u,hu,he⟩ := direction z
  have hl : line A ‖z‖ = 0 := by simp [line,hz]
  have ht := lift hu (Scalar.constant_trajectory hl)
  convert! ht using 1
  · exact he.symm
  · funext t
    unfold spin
    rw [mul_right_comm,he]

theorem radii (hs : ContDiff ℝ 1 A) (hb : Bounded A) {z : ℂ} (hz : z ≠ 0)
    {X : ℝ → ℂ} (hX : Solves (field A) z X) :
    ∃ γ : ℝ → ℝ, Scalar.Trajectory (line A) ‖z‖ γ ∧
      ∀ t, 0 ≤ t → ‖X t‖ = γ t := by
  obtain ⟨u,hu,he⟩ := direction z
  obtain ⟨γ,h₀,hp,hγ⟩ := log_radius hs hb (norm_pos_iff.mpr hz)
  have ht : Scalar.Trajectory (line A) ‖z‖ γ :=
    ⟨h₀,fun t _ => (hγ t).hasDerivWithinAt⟩
  have hx := hX.unique (show Solves (field A) z (spin u γ) from he ▸ lift hu ht)
    (regular hs).locallyLipschitz
  exact ⟨γ,ht,fun t ht => by rw [hx (mem_Ici.mpr ht),norm_spin hu,abs_of_pos (hp _)]⟩

theorem returns_iff (hs : ContDiff ℝ 1 A) (hb : Bounded A) {z : ℂ} (hz : z ≠ 0) :
    Returns A z ↔ A (‖z‖^2) = 0 := by
  constructor
  · rintro ⟨X,hX,T,hT,he⟩
    obtain ⟨γ,hγ,hr⟩ := radii hs hb hz hX
    have ht : γ T = ‖z‖ := by rw [← hr T hT.le,he]
    have hd (t : ℝ) (h : t ∈ Ioo 0 T) : HasDerivAt γ (line A (γ t)) t :=
      (hγ.2 t h.1.le).hasDerivAt (Ici_mem_nhds h.1)
    obtain ⟨t,h,hh⟩ := exists_hasDerivAt_eq_slope γ _ hT
      (hγ.2.continuousOn.mono Icc_subset_Ici_self) hd
    rw [ht,hγ.1,sub_self,zero_div] at hh
    have hst : γ T = γ t := hγ.agree_after (Scalar.constant_trajectory hh)
      (line_lip hs) h.1.le rfl h.2.le
    rw [← hst,ht,line] at hh
    exact (mul_eq_zero.mp hh).resolve_right (norm_ne_zero_iff.mpr hz)
  · intro h
    exact ⟨_,rotates h,2*π,two_pi_pos,by simp [Complex.exp_two_pi_mul_I]⟩

private theorem bounded_of_tail (hc : Continuous A) {R C : ℝ}
    (hb : ∀ x, R ≤ x → |A x| ≤ C) : Bounded A := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc 0 R))
  refine ⟨max B C,fun x hx => ?_⟩
  rcases le_total x R with h|h
  · exact le_max_of_le_left (by simpa using hB x ⟨hx,h⟩)
  · exact le_max_of_le_right (hb _ h)

variable {U : ℕ → ℕ → Prop} {H : Height} (h : Classified U H) (e : ℕ)
include h

theorem bounded_inside (σ : ℝ) : Bounded (inside H e σ) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (fun t => σ*(H e t - 1)) (Icc 0 1) from
      (continuous_const.mul ((h.smooth e).continuous.sub continuous_const)).continuousOn)
  apply bounded_of_tail (inside_C1 h e σ).continuous (R := 1) (C := C)
  intro s hs
  have hp : 0 < s := zero_lt_one.trans_le hs
  have hg := hC s⁻¹ ⟨by positivity,inv_le_one_of_one_le₀ hs⟩
  rw [inside,damp_eq _ hp.ne',abs_mul,abs_of_pos (exp_pos _)]
  rw [Real.norm_eq_abs] at hg
  exact (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)))).trans hg

theorem bounded_outside : Bounded (outside H e) := by
  have hr : Regular (fun e x => H e x - 1) := by simpa using h.formula.sub (.const 1)
  obtain ⟨d,hd⟩ := hr.growth
  obtain ⟨B,hB,hb⟩ := hd e
  let p : Polynomial ℝ := Polynomial.C B * (1+Polynomial.X)^d
  have hp := origin_pos h e
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((eventually_ge_atTop (0:ℝ)).and
    (p.tendsto_div_exp_atTop.eventually (Iio_mem_nhds hp)))
  apply bounded_of_tail (outside_smooth h e).continuous (R := R) (C := 1)
  intro x hx
  have ht : p.eval x / exp x < H e 0 - 1 := (hR x hx).2
  have hu := hb x
  rw [abs_of_nonneg (hR x hx).1] at hu
  simp only [p,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X] at ht
  rw [outside,abs_mul,abs_neg,abs_of_pos (div_pos (exp_pos _) hp),exp_neg]
  field_simp
  linarith [(div_lt_iff₀ (exp_pos x)).mp ht]

theorem outside_trap (r : ℝ) :
    ∃ b : ℝ, r ≤ b ∧ 0 < b ∧ line (outside H e) b ≤ 0 := by
  by_cases hf : Set.Finite {n | U e n}
  · obtain ⟨R,hR⟩ := h.tail e hf
    obtain ⟨b,hb⟩ := exists_gt (max r (max R 1))
    simp only [max_lt_iff] at hb
    have hp := zero_lt_one.trans hb.2.2
    have hs := hR (b^2) (by nlinarith [hb.2.1,le_abs_self (b^2)])
    exact ⟨b,hb.1.le,hp,mul_nonpos_of_nonpos_of_nonneg
      (outside_neg h e (by linarith : 1 < H e (b^2))).le hp.le⟩
  · obtain ⟨s,hs,he⟩ := large_zeros h e hf (r^2)
    have hp := (sq_nonneg _).trans_lt hs
    refine ⟨√s,(le_abs_self _).trans ?_,sqrt_pos.mpr hp,?_⟩
    · simpa [sqrt_sq_eq_abs] using sqrt_le_sqrt hs.le
    · rw [line,sq_sqrt hp.le,(outside_root h e s).mpr he,zero_mul]

theorem outside_bounded_orbits {z : ℂ} {X : ℝ → ℂ} (hx : Solves (field (outside H e)) z X) :
    ∃ R : ℝ, ∀ t ≥ 0, ‖X t‖ ≤ R := by
  have hs := outside_smooth h e
  by_cases hz : z = 0
  · subst z
    have hc : Solves (field (outside H e)) 0 (fun _ => 0) :=
      ⟨rfl,(isIntegralCurve_const (by simp [field])).isIntegralCurveOn _⟩
    have he := hx.unique hc (Radial.regular hs).locallyLipschitz
    exact ⟨0,fun t ht => by simp [he (mem_Ici.mpr ht)]⟩
  obtain ⟨γ,hγ,hg⟩ := radii hs (bounded_outside h e) hz hx
  obtain ⟨b,hb,_,hb'⟩ := outside_trap h e ‖z‖
  refine ⟨b,fun t ht => ?_⟩
  rw [hg t ht]
  exact hγ.upper (line_lip hs) hb' le_rfl (hγ.1.symm ▸ hb) ht

end Plane.Cross
