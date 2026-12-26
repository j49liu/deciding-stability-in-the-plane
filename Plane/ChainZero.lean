import Plane.ChainLocal

/-! # Detecting nonzero analytic germs by polynomial derivatives -/
noncomputable section
namespace Plane.Chain
open Euler.Net Filter Topology
variable {e : ℕ} {v : ℕ → Pt → ℝ} {p : Poly}

def line (v : ℕ → Pt → ℝ) (s : ℕ) (p : Poly) := eval v p ∘ ray s

theorem System.line_analytic (h : System e v) (s : ℕ) (p : Poly) :
    AnalyticAt ℝ (line v s p) 0 := by
  have hr : AnalyticAt ℝ (ray s) 0 := by
    apply AnalyticAt.pi
    intro i
    fin_cases i <;> simp [ray] <;> fun_prop
  have hp : AnalyticAt ℝ (eval v p) (ray s 0) := by rw [ray_zero]; exact h.poly p
  exact hp.comp hr

theorem on_line (h : System e v) (s n : ℕ) (p : Poly) :
    iteratedDeriv n (line v s p) 0 = value (initial e) (steps e s p n) := by
  have he := iterated_value (h.on_ray s) p n
  rw [show (fun i => v i (ray s 0)) = initial e from by rw [ray_zero]; exact funext h.init] at he
  exact he


theorem zero_line (n : ℕ) : iteratedDeriv n (fun _ : ℝ => (0:ℝ)) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ',show deriv (fun _ : ℝ => (0:ℝ)) = fun _ : ℝ => 0 by
      ext; simp]
    exact ih

theorem vanishes_iff (h : System e v) :
    Vanishes v p ↔ ∀ s n, iteratedDeriv n (line v s p) 0 = 0 := by
  constructor
  · intro hp s n
    have he : line v s p =ᶠ[𝓝 0] fun _ => 0 := (ray_tends s).eventually hp
    exact (he.iteratedDeriv_eq n).trans (zero_line n)
  intro hp
  let F := fun z : Pt => fun _ : Fin 2 => eval v p z
  have hf : AnalyticAt ℝ F 0 := AnalyticAt.pi (fun _ => h.poly p)
  obtain ⟨A,ha⟩ := BlowupLift.Taylor.of_analytic hf
  have hz : A = 0 := by
    funext ⟨i,j⟩ k
    let n := i+j
    have hv (s : ℕ) (_ : s < n+1) :
        ∑ l ∈ Finset.range (n+1), (s:ℝ)^l * A (n-l,l) k =
        ∑ l ∈ Finset.range (n+1), (s:ℝ)^l * 0 := by
      simp only [mul_zero,Finset.sum_const_zero]
      exact (mul_eq_zero.mp ((ray_deriv ha s k n).symm.trans (hp s n))).resolve_left (by positivity)
    simpa [n] using grid (n := n) (u := fun l => A (n-l,l) k)
      (v := fun _ => 0) hv (j := j) (by unfold n;omega)
  rw [hz] at ha
  unfold Vanishes
  filter_upwards [ha] with z ht
  have hz' : AlgebraicSeries.term 0 z = fun _ => 0 := by funext i; simp [AlgebraicSeries.term]
  rw [hz'] at ht
  have hm : F z = 0 := ht.unique hasSum_zero
  exact congrFun hm 0

theorem vanishes_steps (h : System e v) :
    Vanishes v p ↔ ∀ s n, value (initial e) (steps e s p n) = 0 := by
  simp only [vanishes_iff h,on_line h]

end Plane.Chain
