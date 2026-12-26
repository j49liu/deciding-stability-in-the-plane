import Plane.ApproxRadial
import Plane.PoleGevrey

/-! # Uniform bounds for the inverted field before the exponential factor -/
noncomputable section
namespace Plane.Approx
open Euler.Net Evolution
open Escape (coords field scaled inverted brakeSpeed EscapeFamily Formula)
open scoped ContDiff

theorem Tube.subst {U : ℕ → Set Pt} {r : ℕ → Pt → ℝ} (hw : Weight U r)
    {P : ℕ → Pt → ℝ} {g : ℕ → Pt → Pt}
    (hp : Sine P) (hg : ∀ i, Tube U r (fun e p => g e p i)) :
    Tube U r (fun e p => P e (g e p)) := by
  induction hp with
  | const z => exact Tube.const hw _
  | param => exact Tube.param hw
  | coord i => exact hg i
  | add _ _ ih ig => exact ih.add hw ig
  | mul _ _ ih ig => exact ih.mul hw ig
  | sin _ _ ih => exact ih.sin hw

def poleCore (M : ℕ) (H : Formula) (j : Fin 2) (e : ℕ) (p : Pt) : ℝ :=
  let V := field M H e (t p • p)
  2 * (p 0 * V 0 + p 1 * V 1) * p j - (p 0 ^ 2 + p 1 ^ 2) * V j

theorem pole_tube {H : Formula} {M : ℕ} (h : EscapeFamily H M) (j : Fin 2) :
    Tube D radial (poleCore M H j) := by
  have hv (i : Fin 2) : Tube D radial (fun e p => field M H e (t p • p) i) :=
    Tube.subst weight (g := fun _ p => t p • p) (h.formula i)
      (fun k => reciprocal.mul weight (Tube.coord weight k))
  have hx := Tube.coord weight 0
  have hy := Tube.coord weight 1
  have hd := (hx.mul weight (hv 0)).add weight (hy.mul weight (hv 1))
  have hr := (hx.pow weight 2).add weight (hy.pow weight 2)
  exact (((Tube.const weight 2).mul weight hd).mul weight (Tube.coord weight j)).sub
    weight (hr.mul weight (hv j))

private theorem norm_sq (p : Pt) : ‖coords.symm p‖^2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rfl

private theorem inner_coords (p q : Pt) :
    inner ℝ (coords.symm p) (coords.symm q) = p 0 * q 0 + p 1 * q 1 := by
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  change q 0 * p 0 - q 1 * (-p 1) = _
  ring

theorem pole_eq (M : ℕ) (H : Formula) (j : Fin 2) (e : ℕ) (p : Pt) :
    coords (inverted brakeSpeed M H e (coords.symm p)) j =
      Real.exp (1 - Real.exp (t p)) * poleCore M H j e p := by
  have hi : coords (invPoint (coords.symm p)) = t p • p := by
    rw [invPoint_def, map_smul, norm_sq, coords.apply_symm_apply]
    rfl
  have hh : brakeSpeed (invPoint (coords.symm p)) = Real.exp (1 - Real.exp (t p)) := by
    rw [brakeSpeed, invPoint_norm, inv_pow, norm_sq]
    rfl
  rw [inverted, invField, scaled, hi, hh, real_inner_smul_right, inner_coords, norm_sq]
  simp only [map_sub, map_smul, coords.apply_symm_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, poleCore]
  ring


theorem scalar_smooth {f : ℂ → ℂ} (h : ContDiff ℝ ∞ f) (j : Fin 2) :
    ContDiff ℝ ∞ (fun p => coords (f (coords.symm p)) j) :=
  (contDiff_apply ℝ ℝ j).comp (coords.contDiff.comp (h.comp coords.symm.contDiff))

theorem scalar_flat {f : ℂ → ℂ} (h : ContDiff ℝ ∞ f)
    (hz : ∀ n, iteratedFDeriv ℝ n f 0 = 0) (j : Fin 2) (n : ℕ) :
    iteratedFDeriv ℝ n (fun p => coords (f (coords.symm p)) j) 0 = 0 := by
  let L := coords.symm.toContinuousLinearMap
  let K : ℂ →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp coords.toContinuousLinearMap
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  change iteratedFDeriv ℝ n (K ∘ (f ∘ L)) 0 = 0
  rw [K.iteratedFDeriv_comp_left (h.comp L.contDiff).contDiffAt hn,
    L.iteratedFDeriv_comp_right h 0 hn, map_zero, hz]
  ext
  simp

private theorem pole_regular {H : Formula} {M : ℕ} (h : EscapeFamily H M) (e : ℕ) :
    ContDiff ℝ ∞ (inverted brakeSpeed M H e) ∧
      ∀ n, iteratedFDeriv ℝ n (inverted brakeSpeed M H e) 0 = 0 := by
  obtain ⟨a,ha,_,ha'⟩ := Pole.sine_good (h.formula 0) e
  obtain ⟨b,hb,_,hb'⟩ := Pole.sine_good (h.formula 1) e
  have hreg : ∀ z, AnalyticAt ℝ brakeSpeed z := fun z =>
    (analyticAt_const.sub (Escape.norm_analytic z).rexp).rexp
  obtain ⟨hs,hz,_⟩ := Pole.damped (d := fun z => Complex.exp (1-Complex.exp z))
    (f := inverted brakeSpeed M H e) (Pole.core_good ha hb)
    (fun z _ => congrFun (Pole.restrict (M := M) (H := H) (e := e) ha' hb').symm z)
    (fun z => (analyticAt_const.sub analyticAt_id.cexp).cexp)
    (by norm_num : (1:ℝ) ≤ 2) (fun _ hv _ hw => Pole.close_bound hv hw)
    (by simp [inverted]) (fun z hz => (Escape.pole_analytic h e hreg z hz).contDiffAt)
  exact ⟨hs, hz⟩

theorem pole_smooth {H : Formula} {M : ℕ} (h : EscapeFamily H M) (j : Fin 2) (e : ℕ) :
    ContDiff ℝ ∞ (fun p => coords (inverted brakeSpeed M H e (coords.symm p)) j) :=
  scalar_smooth (pole_regular h e).1 j

theorem pole_flat {H : Formula} {M : ℕ} (h : EscapeFamily H M) (j : Fin 2) (e n : ℕ) :
    iteratedFDeriv ℝ n (fun p => coords (inverted brakeSpeed M H e (coords.symm p)) j) 0 = 0 :=
  scalar_flat (pole_regular h e).1 (pole_regular h e).2 j n

end Plane.Approx
