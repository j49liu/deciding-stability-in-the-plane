import Plane.ScoreContinue

/-! # Sine annuli ensure completeness in both directions -/
noncomputable section
namespace Plane.Escape
open Real Set Filter Topology

theorem brake_roots (R : ℝ) : ∃ a, R < a ∧ a*sin a^2 = 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max R 1)
  have h : max R 1 < n*π := hn.trans_le
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [pi_gt_three]))
  rw [max_lt_iff] at h
  have hc : Continuous (fun s : ℝ => s*sin s^2) := by fun_prop
  have h₁ : n*π ≤ n*π + π/2 := le_add_of_nonneg_right pi_div_two_pos.le
  have h₂ : 1 ≤ (n*π + π/2)*sin (n*π + π/2)^2 := by
    rw [add_comm,sin_add_nat_mul_pi,sin_pi_div_two,mul_one,← pow_mul,mul_comm n,pow_mul]
    norm_num
    linarith [pi_pos]
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc h₁ hc.continuousOn
    (show 1 ∈ Icc (n*π*sin (n*π)^2) _ from ⟨by simp,h₂⟩)
  exact ⟨a,h.1.trans_le ha.1,he⟩

theorem brake_root_value {a : ℝ} (ha : 0 < a) (h : a * sin a^2 = 1) :
    brake a = 2/a^2 := by
  have ht : sin a^2 = 1/a := (eq_div_iff ha.ne').mpr (by rwa [mul_comm])
  rw [brake,show sin a^4 = (sin a^2)^2 by ring,show sin a^8 = (sin a^2)^4 by ring,ht]
  field_simp
  ring

theorem brake_growth : ∃ C, 0 < C ∧ ∃ k : ℕ, ∀ x y : ℝ,
    0 ≤ x → 0 ≤ y → |brake x - brake y| ≤ C*(1+x+y)^k*|x-y| := by
  have hh : Sine (fun _ (z : Unit → ℝ) => brake (z ())) := by
    have hs := Sine.coord ()
    have hi := hs.sin (by simp)
    unfold brake
    simpa using (((Sine.const 1).sub ((hs.pow 2).mul (hi.pow 4))).pow 2).add
      (((Sine.const 2).mul (hs.pow 2)).mul (hi.pow 8))
  obtain ⟨C,hC,k,hk⟩ := hh.growth
  refine ⟨C,hC,k,fun x y hx hy => ?_⟩
  simpa [Pi.sub_def,Real.norm_eq_abs,abs_of_nonneg hx,abs_of_nonneg hy] using
    hk 0 (fun _ => x) (fun _ => y)

theorem small_brake : ∃ r : ℕ, ∀ R : ℝ, ∃ a, R < a ∧ 4 ≤ a ∧
    ∀ s ∈ Icc a (a+1/a^r), brake s ≤ 1/a := by
  obtain ⟨C,hC,k,hk⟩ := brake_growth
  refine ⟨k+3,fun R => ?_⟩
  obtain ⟨a,ha,he⟩ := brake_roots (max R (max 4 (C*4^k)))
  rw [max_lt_iff,max_lt_iff] at ha
  have ha₀ : 0 < a := by linarith [ha.2.1]
  refine ⟨a,ha.1,ha.2.1.le,fun s hs => ?_⟩
  have hw : 1/a^(k+3) ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_pow₀ (by linarith [ha.2.1])) |>.trans (by norm_num)
  have hs₀ := ha₀.le.trans hs.1
  have ht : |brake s - brake a| ≤ C*(4*a)^k*(1/a^(k+3)) := by
    refine (hk s a hs₀ ha₀.le).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith [hs.2,ha.2.1]) _) hC.le) ?_ (abs_nonneg _) (by positivity))
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2]
  have hu : C*(4*a)^k*(1/a^(k+3)) ≤ 1/a^2 := by
    rw [mul_pow,pow_add]
    field_simp
    exact ha.2.2.le
  have hv : 1/a^2 + 2/a^2 ≤ 1/a := by
    field_simp
    linarith [ha.2.1]
  rw [brake_root_value ha₀ he] at ht
  linarith [le_abs_self (brake s - 2/a^2)]

variable {H : Formula} {U : ℕ → ℕ → Prop} (h : BandScore U H)

include h in
theorem radial_growth : ∃ C, 0 < C ∧ ∃ d : ℕ, ∀ (e : ℕ) (z : Pt),
    |radial (field 0 H e) z| ≤ C*(1+e+‖z‖)^d*‖z‖ := by
  have hs : Sine (fun e z => radial (field 0 H e) z) := by
    unfold radial
    simpa using (Sine.const 2).mul (((Sine.coord 0).mul (field_sine h 0 0)).add
      ((Sine.coord 1).mul (field_sine h 0 1)))
  obtain ⟨C,hC,d,hd⟩ := hs.growth
  exact ⟨C,hC,d,fun e z => by simpa [radial] using hd e z 0⟩

theorem radial_eq (H : Formula) (M e : ℕ) (z : Pt) :
    radial (field M H e) z = brake (radiusSq z)^M * radial (field 0 H e) z := by
  simp [radial,field,rate,factor,radiusSq]
  ring


include h

theorem field_slow : ∃ M : ℕ, ∀ e, SlowAnnuli (field M H e) := by
  obtain ⟨C,hC,d,hd⟩ := radial_growth h
  obtain ⟨r,hr⟩ := small_brake
  refine ⟨r+(d+2), fun e R T hT => ?_⟩
  obtain ⟨a,ha,ha₄,hb⟩ := hr (max R (max (e:ℝ) (2*C*4^d*T)))
  rw [max_lt_iff,max_lt_iff] at ha
  have ha₀ : 0 < a := by linarith
  refine ⟨a,1/a^r,ha.1.le,by positivity,fun z hz => ?_⟩
  have hw : 1/a^r ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith))
  have hn : ‖z‖ ≤ 2*a := (norm_radius z).trans (by linarith [hz.2])
  have hz' : 1 + (e:ℝ) + ‖z‖ ≤ 4*a := by linarith [ha.2.1]
  rw [radial_eq,abs_mul,abs_of_pos (pow_pos (brake_pos _) _)]
  refine lt_of_le_of_lt (mul_le_mul
    (pow_le_pow_left₀ (brake_pos _).le (hb _ hz) _)
    ((hd e z).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hz' _) hC.le) hn (norm_nonneg _) (by positivity)))
    (abs_nonneg _) (by positivity)) ?_
  rw [pow_add,div_pow,div_pow,pow_add,mul_pow]
  field_simp
  rw [pow_add,one_pow,one_pow]
  linarith [mul_lt_mul_of_pos_right ha.2.2 (show 0 < a^d*a by positivity)]

theorem locallyLipschitz (M e : ℕ) : LocallyLipschitz (field M H e) := by
  have hd : ContDiff ℝ 1 (field M H e) := contDiff_pi.mpr
    (fun i => (field_sine h M i).analytic e |>.contDiff)
  exact hd.locallyLipschitz

theorem complete_field : ∃ M : ℕ, ∀ e z,
    ∃ γ, γ 0 = z ∧ IsIntegralCurve γ (fun _ => field M H e) := by
  obtain ⟨M,hM⟩ := field_slow h
  exact ⟨M,fun e z => global_curve (locallyLipschitz h M e) (hM e) z⟩

end Plane.Escape
