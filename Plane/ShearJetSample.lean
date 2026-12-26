import Plane.ShearJetCurve

/-!
# Sampling the sheared field along integer rays

One additional Taylor coefficient of the implicit curve supplies
the highest derivative term in the second component.
-/
noncomputable section
namespace Plane.Foliate.ShearJet
open Euler.Net Filter Topology AlgebraicSeries BlowupJet Finset
open Resolve (Jet Expansion)
open Branch (jet jet_coeff)

def Data (e d n s T u w : ℕ) :=
  Isolates.Valid machine e ((n+1)+(n+1)) T ∧ Fits d (n+1) u ∧ Adjust u s (n+1) w

def sample (T u w n : ℕ) (k : Fin 2) :=
  if k = 0 then Curve.value (read T) 1 w 0 n
  else Curve.value (read T) 1 w 1 n -
    ∑ i ∈ range (n+1), (Curve.entry u 1 (i+1) * ((i+1:ℕ):ℝ)) *
      Curve.value (read T) 1 w 0 (n-i)

def rowSum (B : Jet) (n s : ℕ) (k : Fin 2) :=
  ∑ j ∈ range (n+1), (s:ℝ)^j * B (n-j,j) k

variable {e d n s T u w : ℕ} {ψ : ℝ → ℝ} {A B : Jet} {F : Pt → Pt}

theorem data_exists (he : Coefficients machine e A) (h : Implicit d ψ) (n s : ℕ) :
    ∃ T u w, Data e d n s T u w := by
  obtain ⟨T,hT⟩ := table_exists he ((n+1)+(n+1))
  obtain ⟨u,hu⟩ := h.fits (n+1)
  obtain ⟨w,hw⟩ := adjust_exists u s (n+1)
  exact ⟨T,u,w,hT,hu,hw⟩

theorem Data.eval (ht : Data e d n s T u w) (he : Coefficients machine e A)
    (hf : Expansion A F) (h : Implicit d ψ) (k : Fin 2) {i : ℕ} (hi : i ≤ n) :
    PowerSeries.coeff i (jet (fun x => F ![x,tilted ψ s x] k)) =
      Curve.value (read T) 1 w k i := by
  have hi' := hi.trans (Nat.le_succ n)
  rw [Curve.value_read he ht.1 k hi',ht.2.2.eval ht.2.1 h hf k hi']

theorem Data.derivative_coeff (ht : Data e d n s T u w) (h : Implicit d ψ) {i : ℕ} (hi : i ≤ n) :
    PowerSeries.coeff i (jet (deriv ψ)) =
      Curve.entry u 1 (i+1) * ((i+1:ℕ):ℝ) := by
  rw [Branch.jet_deriv h.1,PowerSeries.coeff_derivative,
    ht.2.1.coeff h (Nat.succ_le_succ hi),Nat.cast_add,Nat.cast_one]

theorem Data.correct (ht : Data e d n s T u w) (he : Coefficients machine e A)
    (hf : Expansion A F) (h : Implicit d ψ) (hb : Expansion B (sheared F ψ)) (k : Fin 2) :
    sample T u w n k = rowSum B n s k := by
  have hr : PowerSeries.coeff n (jet (fun t => sheared F ψ (Chain.ray s t) k)) =
      rowSum B n s k := by
    rw [jet_coeff,Chain.ray_deriv hb,mul_div_cancel_left₀ _ (by positivity)]
    rfl
  rw [← hr]
  fin_cases k
  · exact (ht.eval he hf h 0 le_rfl).symm
  let g := fun k : Fin 2 => fun x => F ![x,tilted ψ s x] k
  have ha (k : Fin 2) : AnalyticAt ℝ (g k) 0 := by
    simpa only [g,Sign.arc,one_mul] using
      Sign.along hf 1 (h.tilt s).1 (h.tilt s).2 k
  change Curve.value (read T) 1 w 1 n - _ =
    PowerSeries.coeff n (jet (fun t => g 1 t - deriv ψ t * g 0 t))
  rw [Branch.jet_sub (ha 1) (h.1.deriv.fun_mul (ha 0)),map_sub,
    Branch.jet_mul h.1.deriv (ha 0),PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (jet (deriv ψ)) * PowerSeries.coeff j (jet (g 0)))]
  refine congrArg₂ (· - ·) (ht.eval he hf h 1 le_rfl).symm (sum_congr rfl ?_)
  intro i hi
  exact congrArg₂ (· * ·) (ht.derivative_coeff h (Nat.le_of_lt_succ (mem_range.mp hi))).symm
    (ht.eval he hf h 0 (Nat.sub_le n i)).symm

end Plane.Foliate.ShearJet
