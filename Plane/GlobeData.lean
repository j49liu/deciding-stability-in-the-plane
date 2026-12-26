import Plane.GlobeField
import Plane.ApproxSpin

/-! # Rational mixed derivative tables in both sphere charts -/
noncomputable section
namespace Plane.Escape.Globe
open Euler.Net
open Return.Focus (Evaluable)
open Approx (Tube Weight)
open scoped ContDiff

private def square (_ : ℕ) (p : Pt) := p 0 * p 0 + p 1 * p 1

private theorem weight : Weight (fun _ => Set.univ) square :=
  ⟨fun _ _ _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)⟩

variable {H : Formula} {M : ℕ}

private theorem south_eq (H : Formula) (M : ℕ) (j : Fin 2) (e : ℕ) (p : Pt) :
    coords (south H M e (coords.symm p)) j =
      Real.exp (1 - Real.exp (square e p)) * field M H e p j := by
  have he : ‖coords.symm p‖^2 = square e p := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    rfl
  simp only [south,scaled,brakeSpeed,he,map_smul,coords.apply_symm_apply,Pi.smul_apply,
    smul_eq_mul]

private theorem south_eval (h : EscapeFamily H M) (j : Fin 2) :
    Evaluable (fun e p => coords (south H M e (coords.symm p)) j) := by
  have h₁ : Evaluable (fun _ _ => 1) := by simpa using Evaluable.nat 1
  have hx := Evaluable.coord 0
  have hy := Evaluable.coord 1
  have hq := (hx.mul hx).add (hy.mul hy)
  simp only [south_eq]
  exact (h₁.sub hq.exp).exp.mul (sine_values (h.formula j))

private theorem south_bounds (h : EscapeFamily H M) (j : Fin 2) :
    Approx.Bounds (fun e p => coords (south H M e (coords.symm p)) j) := by
  have hq : Tube (fun _ => Set.univ) square square := by
    have hx := Tube.coord weight 0
    have hy := Tube.coord weight 1
    exact (hx.mul weight hx).add weight (hy.mul weight hy)
  have hg : Tube (fun _ => Set.univ) square (fun e p => field M H e p j) :=
    Tube.subst weight (g := fun _ p => p) (h.formula j) (Tube.coord weight)
  obtain ⟨k,G,hG,hk⟩ := hg.disk weight
  obtain ⟨m,L,hL,hm⟩ := hq.disk weight
  apply Approx.cauchy weight (fun e => Approx.scalar_smooth (south_smooth h e) j)
    (fun _ _ hp => (hp trivial).elim) (m+k)
    (fun c => 9 * Real.exp (1-square c.1 c.2.2) * Approx.scale square c ^ k)
  · intro c hc
    have hu : 0 < Approx.scale square c := by linarith [weight.large c hc]
    refine ⟨fun w => Complex.exp (1 - Complex.exp (L c.1 w)) * G c.1 w,?_,
      by positivity,?_⟩
    · filter_upwards with p
      rw [south_eq,hL,hG]
      push_cast
      rfl
    intro w hw
    obtain ⟨hl,hd,_⟩ := hm c hc w (Approx.radius_mono weight hc (by omega : m ≤ m+k) hw)
    obtain ⟨hg,_,hb⟩ := hk c hc w (Approx.radius_mono weight hc (by omega : k ≤ m+k) hw)
    refine ⟨(analyticAt_const.sub hl.cexp).cexp.mul hg,?_⟩
    rw [norm_mul]
    exact mul_le_mul (Approx.brake (weight.nonneg c.1 _ hc.1) hd) hb (norm_nonneg _) (by positivity)
  obtain ⟨B,hB,hb⟩ := Approx.brake_bound (m+k) k
  exact ⟨B,hB,fun c hc n => hb _ _ n _ (weight.nonneg c.1 _ hc.1)⟩

theorem south_uniform (h : EscapeFamily H M) (j : Fin 2) :
    Approx.Uniform (fun e p => coords (south H M e (coords.symm p)) j) :=
  Approx.tabulate (south_bounds h j) (south_eval h j)

theorem north_uniform (h : EscapeFamily H M) (j : Fin 2) :
    Approx.Uniform (fun e p => coords (north H M e (coords.symm p)) j) := by
  have hb := Approx.damped (Approx.pole_tube h j) (Approx.pole_smooth h j)
    (Approx.pole_flat h j) (a := 1) le_rfl (fun e p _ => Approx.pole_eq M H j e p)
  simp only [north,Pi.neg_apply,map_neg]
  exact Approx.tabulate hb.neg (Evaluable.neg (Pole.field_evaluates h j))

end Plane.Escape.Globe
