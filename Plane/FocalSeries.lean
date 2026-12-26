import Plane.FocalSigns
import Plane.RotationExtension

/-! # From analytic Taylor series to binary forms -/
noncomputable section
namespace Plane.Focal
open Return.Rotation.Complexification Finset Complex

variable {α : Type} {A : Subalgebra ℚ (α → ℝ)} {F : ℕ → Vector α}
    {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ} {a : α}

theorem Taylor.of_series (hp : HasFPowerSeriesAt f p 0) (hz : f 0 = 0)
    (hF : ∀ i z, F i a z = p (i+1) (fun _ => z)) : Taylor F a f := by
  intro n
  have h := hp.isBigO_sub_partialSum_pow (n+2)
  simpa only [FormalMultilinearSeries.partialSum,sum_range_succ' _ (n+1),
    hp.coeff_zero,hz,zero_add,add_zero,hF] using h

def diagonal (p : α → FormalMultilinearSeries ℝ ℂ ℂ) (i : ℕ) (a : α) (z : ℂ) :=
  p a (i+1) (fun _ => z)

theorem linear_jet {p : α → FormalMultilinearSeries ℝ ℂ ℂ} {g : α → ℂ → ℂ}
    (hp : ∀ a, HasFPowerSeriesAt (g a) (p a) 0)
    (hd : ∀ a, HasFDerivAt (g a) (I • ContinuousLinearMap.id ℝ ℂ) 0) :
    diagonal p 0 = J := by
  funext a z
  exact DFunLike.congr_fun ((hp a).hasFDerivAt.unique (hd a)) z

private theorem prod_form {n : ℕ} (A : Subalgebra ℚ (α → ℝ)) (e : Fin n → Bool)
    {v : α → ℝ} (hv : v ∈ A) :
    Form A n (fun a z => (∏ j, part (e j) z) * v a) := by
  let i := #{j | e j ≠ true}
  let k := #{j | e j = true}
  have he : k+i = n := by simpa [i,k] using
    (card_filter_add_card_filter_not (s := univ) (fun j => e j = true))
  have hh := Form.term hv i k
  rw [Nat.add_comm,he] at hh
  convert hh using 1
  funext a z
  simp only [part,prod_ite,prod_const,scale,mon]
  change z.im^k * z.re^i * v a = v a * (z.re^i * z.im^k)
  ring

theorem diagonal_field (p : α → FormalMultilinearSeries ℝ ℂ ℂ)
    (hp : ∀ (n : ℕ) (e : Fin (n+1) → Bool) (b : Bool),
      (fun a => part b (p a (n+1) (fun j => dir (e j)))) ∈ A) (i : ℕ) :
    Field A (i+1) (diagonal p i) := by
  have hf (b : Bool) : Form A (i+1) (fun a z => part b (diagonal p i a z)) := by
    have hh := Form.sum univ (fun e _ => prod_form A e (hp i e b))
    convert hh using 1
    funext a z
    have he := (p a (i+1)).map_sum (α := fun _ => Bool) (fun _ b => part b z • dir b)
    simp only [parts] at he
    rw [diagonal,he]
    cases b <;> simp only [part,Bool.false_eq_true,ite_false,ite_true,
      re_sum,im_sum,Finset.sum_apply]
    all_goals
      apply sum_congr rfl
      intro e _
      erw [(p a (i+1)).map_smul_univ (fun j => part (e j) z) (fun j => dir (e j))]
      simp only [smul_re,smul_im,smul_eq_mul];rfl
  exact ⟨hf false,hf true⟩

end Plane.Focal
