import Plane.Polydisk
import Plane.Tame

/-! # Bounds for the holomorphic factors before damping -/
noncomputable section
namespace Plane.Pole
open Tame Escape Evolution Metric

abbrev Controlled := Good D U embed

theorem variable_good (i : Fin 2) : Controlled (fun w => w i) :=
  good_coord large i ⟨0,fun z hz => by simpa using (component_bound i z).trans hz.2.le⟩

theorem square_good : Controlled square := Good.add large
  (Good.mul large (variable_good 0) (variable_good 0))
  (Good.mul large (variable_good 1) (variable_good 1))

theorem r_good : Controlled R := Good.add large (variable_good 0)
  (Good.mul large (variable_good 1) (good_const large Complex.I))

theorem core_good {a b : Space → ℂ} (ha : Controlled a) (hb : Controlled b) :
    Controlled (B a b) := Good.add large
  (Good.mul large (Good.mul large (good_const large 2) (Good.add large
    (Good.mul large (variable_good 0) ha) (Good.mul large (variable_good 1) hb))) r_good)
  (Good.mul large (Good.mul large (good_const large (-1)) square_good)
    (Good.add large ha (Good.mul large hb (good_const large Complex.I))))

theorem reciprocal_real (z : ℂ) : reciprocal (embed z) = ((U z-1:ℝ) : ℂ) := by
  simp [reciprocal,sq_real,U,inv_pow]


theorem controlled_disk {f : Space → ℂ} (hf : Controlled f) :
    ∃ k : ℕ, ∀ x ∈ D, ∀ w ∈ ball (embed x) ((U x ^ k)⁻¹),
      AnalyticAt ℂ f w ∧ ‖f w - f (embed x)‖ ≤ 1/4 ∧ ‖f w‖ ≤ U x ^ k := by
  obtain ⟨m,hm⟩ := hf
  refine ⟨m+2,fun x hx w hw => ?_⟩
  have h := large x hx
  have hu : 1 ≤ U x := by linarith
  have hp : 0 < U x := by linarith
  rw [mem_ball,dist_eq_norm] at hw
  have h4 : 4 * U x ^ m ≤ U x ^ (m+2) := by
    rw [pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hm' := hm x hx
  obtain ⟨ha,hb⟩ := hm'.2 w (hw.trans_le (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ hu (by omega))))
  have hs : ‖f w - f (embed x)‖ ≤ 1/4 := by
    refine hb.trans ((mul_le_mul_of_nonneg_left hw.le (by positivity)).trans ?_)
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨ha,hs,?_⟩
  have hone : 1 ≤ U x ^ m := one_le_pow₀ hu
  linarith [norm_le_norm_sub_add (f w) (f (embed x)),hm'.1]


theorem reciprocal_good : Controlled reciprocal := by
  refine Good.inv large square_good ⟨1,fun z hz => ?_⟩
  rw [sq_real,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_one]
  have hp := norm_pos_iff.mpr hz.1
  rw [inv_le_comm₀ (show 0 < U z by linarith [large z hz]) (by positivity)]
  unfold U
  rw [inv_pow]
  linarith

theorem analytic_coord (w : Space) (i : Fin 2) : AnalyticAt ℂ (fun z : Space => z i) w :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt _

theorem analytic_square (w : Space) : AnalyticAt ℂ square w :=
  ((analytic_coord w 0).mul (analytic_coord w 0)).add
    ((analytic_coord w 1).mul (analytic_coord w 1))

theorem analytic_reciprocal {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ reciprocal (embed z) :=
  (analytic_square _).inv (by simp [sq_real,hz])

theorem analytic_R (w : Space) : AnalyticAt ℂ R w :=
  (analytic_coord w 0).add ((analytic_coord w 1).mul analyticAt_const)

theorem analytic_B {a b : Space → ℂ} {w : Space}
    (ha : AnalyticAt ℂ a w) (hb : AnalyticAt ℂ b w) : AnalyticAt ℂ (B a b) w :=
  ((analyticAt_const.mul (((analytic_coord w 0).mul ha).add
    ((analytic_coord w 1).mul hb))).mul (analytic_R w)).add
    ((analyticAt_const.mul (analytic_square w)).mul (ha.add (hb.mul analyticAt_const)))

theorem sine_good {p : ℕ → Pt → ℝ} (h : Sine p) (e : ℕ) :
    ∃ f : Space → ℂ, Controlled f ∧ (∀ z, z ≠ 0 → AnalyticAt ℂ f (embed z)) ∧
      ∀ z, f (embed z) = (p e (coords (invPoint z)) : ℂ) := by
  induction h with
  | const n => exact ⟨_,good_const large (n : ℝ),fun _ _ => analyticAt_const,fun _ => rfl⟩
  | param => exact ⟨_,good_const large (e : ℝ),fun _ _ => analyticAt_const,fun _ => rfl⟩
  | coord i => exact ⟨_,Good.mul large reciprocal_good (variable_good i),
      fun _ hz => (analytic_reciprocal hz).mul (analytic_coord _ _),fun z => image_real z i⟩
  | add _ _ hf hg =>
    obtain ⟨f,hf,af,he⟩ := hf
    obtain ⟨g,hg,ag,he'⟩ := hg
    exact ⟨_,Good.add large hf hg,fun z hz => (af z hz).add (ag z hz),fun z => by simp [he,he']⟩
  | mul _ _ hf hg =>
    obtain ⟨f,hf,af,he⟩ := hf
    obtain ⟨g,hg,ag,he'⟩ := hg
    exact ⟨_,Good.mul large hf hg,fun z hz => (af z hz).mul (ag z hz),fun z => by simp [he,he']⟩
  | sin _ _ hf =>
    obtain ⟨f,hf,af,he⟩ := hf
    exact ⟨_,Good.sin large hf (fun z _ => by simp [he]),
      fun z hz => Complex.analyticAt_sin.comp (af z hz),fun z => by simp [he]⟩

end Plane.Pole
