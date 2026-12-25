import Plane.CutoffTurn

/-!
# Periodic orbits and the band around a missing circle

The monotonicity argument is applied to every Cartesian solution.
A return forces the entire forward orbit to stay at its initial
radius. On the first positive-axis hit this gives a fixed point of
the radial return map.
-/

noncomputable section
namespace Plane.Cutoff
open Plane.Return.Cutoff Evolution Filter Topology Set Real
variable {U : ℕ → ℕ → Prop} {G : ℕ → ℝ → ℝ → ℝ} {e n : ℕ} {σ : ℝ}
  {z : ℂ} {H : ℝ → ℝ → ℝ}

theorem Q_vanishes (hs : BandScore U G) (hm : ¬ U e (n+1))
    (hb : |1/‖z‖^2 - π*(n+1:ℝ)| ≤ 1/64) : Q (G e) z = 0 := by
  have hH := hs.missing e _ hm (z.re/z.im) (1/‖z‖^2) (by
    rw [abs_of_nonneg (show 0 ≤ 1/‖z‖^2 by positivity),Nat.cast_add,Nat.cast_one]
    exact hb)
  simp only [Q,χ,ite_eq_right (not_lt.mpr (sub_nonpos.mpr hH.le)),mul_zero,ite_self]

theorem coeff_zero (hs : BandScore U G) (hm : ¬ U e (n+1))
    (hz : radius n = ‖z‖) : coeff (G e) z = 0 := by
  have hp := (radius_pos n).trans_eq hz
  have he := (radius_eq hp _).mp hz
  have hQ := Q_vanishes hs hm (z := z) (by rw [he]; norm_num)
  have hsin : sin (1/‖z‖^2) = 0 := by
    rw [he,mul_comm]; simpa using sin_nat_mul_pi (n+1)
  simp only [coeff,hQ,hsin,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero,ite_self]

theorem repeats (h : ContDiff ℝ 1 (coeff H)) (hz : (flow h σ).Returns z) :
    ∀ t : ℝ, 0 ≤ t → ‖(flow h σ).run z t‖ = ‖z‖ := by
  obtain ⟨T,hT,he⟩ := hz.repeat
  intro t ht
  obtain ⟨k,hk⟩ := exists_nat_gt (t/T)
  have hu := ((div_lt_iff₀ hT).mp hk).le
  rcases le_total 0 σ with hσ|hσ
  · have hm := (norm_monotone h z).1 hσ
    exact le_antisymm (by simpa [(he k).2] using hm hu)
      (by simpa [(flow h σ).start] using hm ht)
  · have hm := (norm_monotone h z).2 hσ
    exact le_antisymm (by simpa [(flow h σ).start] using hm ht)
      (by simpa [(he k).2] using hm hu)

variable (hs : BandScore U G) (h : ContDiff ℝ 1 (coeff (G e)))
include hs

theorem return_label (hσ : σ ≠ 0) (hz : z ≠ 0) (hr : (flow h σ).Returns z) :
    ∃ n, ¬ U e (n+1) ∧ radius n = ‖z‖ := by
  have hp := norm_pos_iff.mpr hz
  obtain ⟨t,ht,ht'⟩ := hit_axis h σ z
  have hh := repeats h hr
  rw [hh t ht.1] at ht'
  have he : P h σ ‖z‖ = ‖z‖ := by
    let f := flow h σ
    have hu := hh (t+2*π) (add_nonneg ht.1 two_pi_pos.le)
    rw [f.evolve _ _ _ ht.1 two_pi_pos.le (live h σ _ _),ht'] at hu
    exact hu
  exact ((full_turn h σ (a := ‖z‖+1)).fixed hs hσ ⟨hp,lt_add_one _⟩).mp he

theorem rotates (hm : ¬ U e (n+1)) (hz : radius n = ‖z‖) (σ : ℝ) :
    IsIntegralCurve (fun t : ℝ => Complex.exp (t*Complex.I)*z) (fun _ => field σ (G e)) := by
  intro t
  have hn : radius n = ‖Complex.exp (t*Complex.I)*z‖ := by
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,hz]
  have hd := ((((hasDerivAt_id' t).ofReal_comp).mul_const Complex.I).cexp).mul_const z
  convert! hd using 1
  simp only [field,coeff_zero hs hm hn,mul_zero,Complex.ofReal_zero,zero_add,Complex.ofReal_one]
  ring

theorem returns_iff (hσ : σ ≠ 0) (hz : z ≠ 0) :
    (flow h σ).Returns z ↔ ∃ n, ¬ U e (n+1) ∧ radius n = ‖z‖ := by
  refine ⟨return_label hs h hσ hz,?_⟩
  rintro ⟨n,hm,he⟩
  have ho : ODE.Solves (field σ (G e)) z (fun t : ℝ => Complex.exp (t*Complex.I)*z) :=
    ⟨by simp,fun t _ => (rotates hs hm he σ t).hasDerivWithinAt⟩
  obtain ⟨hl,h'⟩ := (realizes h σ).maximal _ _ ho _ two_pi_pos.le
  exact ⟨_,two_pi_pos,hl,by simpa [Complex.exp_two_pi_mul_I] using h'⟩

include h in
theorem periodic_iff (hσ : σ ≠ 0) (hz : z ≠ 0) :
    (∃ X, ODE.Solves (field σ (G e)) z X ∧ ∃ t : ℝ, 0 < t ∧ X t = z) ↔
    ∃ n, ¬ U e (n+1) ∧ radius n = ‖z‖ := by
  rw [← returns_iff hs h hσ hz]
  constructor
  · rintro ⟨X,hX,t,ht,he⟩
    obtain ⟨hl,hu⟩ := (realizes h σ).maximal _ _ hX _ ht.le
    exact ⟨t,ht,hl,hu.trans he⟩
  · rintro ⟨t,ht,_,he⟩
    exact ⟨_,(realizes h σ).solve z (fun _ _ => live h σ _ _),t,ht,he⟩

end Plane.Cutoff
