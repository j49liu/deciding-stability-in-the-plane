import Plane.CrossPath

noncomputable section
namespace Plane.Cross
open Scalar

variable {ι : Type}

def height [Fintype ι] (F : ℕ → (Option ι → ℝ) → ℝ) (D L e : ℕ) (t : ℝ) :=
  score F e (pack L (path ι D t)) + (Nest.step D (len ι) t)^2


private theorem step_diff (D i : ℕ) : Differentiable ℝ (Nest.step D i) := by
  induction i with
  | zero => exact differentiable_id
  | succ i ih => rw [Nest.step]; fun_prop

variable [Fintype ι] {F : ℕ → (Option ι → ℝ) → ℝ}

theorem height_diff (hF : SineRing F) (D L e : ℕ) : Differentiable ℝ (height F D L e) := by
  let u (x : ℝ) := pack L (path ι D x)
  have hu : Differentiable ℝ u := by
    apply differentiable_pi.mpr
    rintro (_|i)
    · exact differentiable_const _
    · exact step_diff D (rank i)
  have hb : Differentiable ℝ (base F e) :=
    fun x => ((base_ring hF).analytic e x (Set.mem_univ _)).differentiableAt
  have hg : Differentiable ℝ (fun x => ∑ i : ι, gate (steep ι) (u x (some (some (some i))))) :=
    Differentiable.fun_sum fun i _ =>
      (gate_diff (steep ι)).comp (differentiable_pi.mp hu (some (some (some i))))
  exact ((hb.comp hu).add hg).add ((step_diff D (len ι)).pow 2)

end Plane.Cross
