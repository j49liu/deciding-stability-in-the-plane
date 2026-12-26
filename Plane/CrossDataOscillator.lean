import Plane.CrossDataUniform
import Plane.OscResults

/-! # Effective derivatives and common Cartesian jets for the damped oscillator -/
noncomputable section
namespace Plane.Oscillator
open Euler.Net Approx
open Escape (coords)
open Return.Focus (Evaluable)
open scoped ContDiff

private theorem eval_power {f : ℕ → Pt → ℝ} (hf : Evaluable f) (n : ℕ) :
    Evaluable (fun e p => f e p ^ n) := by
  induction n with
  | zero => simpa using Evaluable.nat 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private theorem eval_damping {f : ℕ → Pt → ℝ} (hf : Evaluable f) :
    Evaluable (fun e p => damping (f e p)) :=
  (eval_power hf 2).neg.exp

private theorem tube_damping {f : ℕ → Pt → ℝ}
    (hf : Tube (fun _ => Set.univ) (fun _ _ => 0) f) :
    Tube (fun _ => Set.univ) (fun _ _ => 0) (fun e p => damping (f e p)) := by
  have hw := plain_weight
  have h := (Tube.const hw (-1)).mul hw (hf.pow hw 2)
  simpa only [damping,neg_one_mul] using h.exp_nonpos hw (fun _ _ _ => by simp [sq_nonneg])

namespace Family
variable {k N : ℕ} {H : Cross.Height} (s : Family k H N)
include s

theorem field_evaluates (j : Fin 2) :
    Evaluable (fun e p => coords (field (restoringForce H N e) (coords.symm p)) j) := by
  have hx := Evaluable.coord 0
  have hy := Evaluable.coord 1
  fin_cases j
  · exact hy
  have hu : Evaluable (fun _ _ => 1) := by simpa using Evaluable.nat 1
  have hq := hx.mul ((s.crossing.literal.evaluable (eval_power hx 2)).sub hu)
  have hd := eval_damping hx
  have hf := (hx.mul hd).add ((eval_power hx (2*N+1)).mul (eval_damping hq))
  exact (hd.neg.mul hy).sub hf

theorem field_bounds (j : Fin 2) :
    Bounds (fun e p => coords (field (restoringForce H N e) (coords.symm p)) j) := by
  apply Tube.bounds
  · have hw := plain_weight
    have hx := Tube.coord hw 0
    have hy := Tube.coord hw 1
    fin_cases j
    · exact hy
    have hq := hx.mul hw (((hx.pow hw 2).regular hw s.crossing.formula).sub hw (Tube.const hw 1))
    have hd := tube_damping hx
    have hf := (hx.mul hw hd).add hw ((hx.pow hw (2*N+1)).mul hw (tube_damping hq))
    have ha := ((Tube.const hw (-1)).mul hw hd).mul hw hy
    simp only [neg_one_mul] at ha
    exact ha.sub hw hf
  · intro e
    have hf : ContDiff ℝ ∞ (field (restoringForce H N e)) :=
      field_smooth ((force_smooth (s.crossing.smooth e) N).of_le le_top)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).contDiff.comp
      (coords.contDiff.comp (hf.comp coords.symm.contDiff))

theorem field_uniform (j : Fin 2) :
    Uniform (fun e p => coords (field (restoringForce H N e) (coords.symm p)) j) :=
  tabulate (s.field_bounds j) (s.field_evaluates j)

/-- The correction to the restoring force vanishes through degree k
as a map in both Cartesian variables. -/
theorem field_jet (e : ℕ) {j : ℕ} (hj : j ≤ k) :
    iteratedFDeriv ℝ j (field (restoringForce H N e)) 0 =
      iteratedFDeriv ℝ j (field (fun x => x*damping x)) 0 := by
  let a (x : ℝ) := x * damping x
  let g := restoringForce H N e - a
  let L := Complex.reCLM
  let K : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (-Complex.I)
  have hA : ContDiff ℝ j (restoringForce H N e) :=
    (force_smooth (s.crossing.smooth e) N).of_le le_top
  have ha : ContDiff ℝ j a := by unfold a damping; fun_prop
  have hg : ContDiff ℝ j g := hA.sub ha
  have hz : iteratedFDeriv ℝ j g 0 = 0 := by
    rw [← norm_eq_zero,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    unfold g
    rw [iteratedDeriv_sub hA.contDiffAt ha.contDiffAt,s.jet e hj]
    simp only [a,sub_self,norm_zero]
  have hcz : iteratedFDeriv ℝ j (K ∘ (g ∘ L)) 0 = 0 := by
    rw [K.iteratedFDeriv_comp_left (hg.comp L.contDiff).contDiffAt le_rfl,
      L.iteratedFDeriv_comp_right hg 0 le_rfl,map_zero,hz]
    ext
    simp
  have he : field (restoringForce H N e) = field a + (K ∘ (g ∘ L)) := by
    funext z
    apply Complex.ext <;> simp [K,L,g,field,acceleration,Complex.real_smul]
  rw [he,iteratedFDeriv_add (field_smooth ha) (K.contDiff.comp (hg.comp L.contDiff)),
    Pi.add_apply,hcz,add_zero]

end Family
end Plane.Oscillator
