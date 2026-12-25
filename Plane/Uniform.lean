import Plane.UniformDynamics
import Plane.ReturnDouble

/-! # One possible periodic circle under a fixed global Lipschitz bound -/

noncomputable section
namespace Plane.Interpolation.Uniform
open Plane.Radial Plane.ODE Plane.Jet
variable {R : ℕ → ℕ → Prop} (w : Schedule R) (e : ℕ)

/-- The signed radial coefficient used in the Cartesian vector field. -/
def signed (e : ℕ) := -damped w e

theorem signed_real (s : ℝ) : ((-radial w e) s : ℂ) = signed w e s := by
  simp only [signed,Pi.neg_apply,Complex.ofReal_neg,real]

theorem signed_program : TaylorData (signed w) := by
  refine ⟨(data w).neg.entire,(data w).neg.coeff,order,order_pr,?_⟩
  intro e n p N h
  refine Majorant.tail_of_exp (q := size e (2*(n+1))) ((data w).neg.entire e)
    (fun z hz => ?_) h
  rw [signed,Pi.neg_apply,norm_neg]
  exact disk w e _ hz

theorem cartesian_program :
    Exact (fun q : Binomial.Query ℕ => Binomial.xy (signed w q.1) q.2.1 q.2.2) ∧
    ∃ b : Binomial.Query ℕ → ℕ, Primrec b ∧
      ∀ i R p N, b (i,R,p) ≤ N → Binomial.Tail (signed w i) R p N :=
  ⟨Binomial.query (signed_program w),Binomial.tail (signed_program w)⟩

theorem double {r : ℝ} (hr : 0 < r) (hz : radial w e (r^2) = 0) :
    deriv (line (-radial w e)) r = 0 ∧
    deriv (deriv (line (-radial w e))) r < 0 := by
  let a := fun t : ℝ => -Real.exp (-100*(2^e*t^2)^2)
  let b := fun t : ℝ => profile w e (t^2) * t
  have ha : ContDiff ℝ (1+1) a := by unfold a; fun_prop
  have hb : ContDiff ℝ (1+1) b := ((smooth w e).comp (contDiff_id.pow 2)).mul contDiff_id
  have hA := ha.differentiable (by norm_num)
  have hB := hb.differentiable (by norm_num)
  have hA' := ha.deriv'.differentiable (by norm_num)
  have hB' := hb.deriv'.differentiable (by norm_num)
  have h0 : profile w e (r^2) = 0 := (mul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne'
  have hb0 : b r = 0 := by simp [b,h0]
  have h1 : deriv b r = 0 ∧ 0 < deriv (deriv b) r := radial_double w e hr h0
  have hder : deriv (line (-radial w e)) = deriv a * b + a * deriv b := by
    rw [show line (-radial w e) = a*b from by
      funext t; simp only [line,a,b,Pi.neg_apply,Pi.mul_apply,radial]; ring]
    exact funext fun t => deriv_mul (hA t) (hB t)
  rw [hder,deriv_add ((hA'.mul hB) r) ((hA.mul hB') r),
    deriv_mul (hA' r) (hB r),deriv_mul (hA r) (hB' r)]
  simp only [Pi.add_apply,Pi.mul_apply,hb0,h1.1,mul_zero,zero_add]
  exact ⟨trivial,mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) h1.2⟩

theorem completeness (p : Instance) :
    Index.Complete Scalar.PiTwo (fun i => GAS (vector p.w i)) ∧
    ¬ ComputablePred (fun i => GAS (vector p.w i)) := by
  have he : (fun i => GAS (vector p.w i)) = (fun i => GAS (p.F i)) :=
    funext fun i => propext ((gas p.w i).trans (gas_iff p.w i).symm)
  rw [he]
  exact ⟨p.complete,p.undecidable⟩

/-- The optional strengthening with the same integer Lipschitz bound
for the whole family, including all the completeness instances. -/
theorem one_circle :
    ∃ p : Instance, TaylorData (signed p.w) ∧
      (∀ i, LipschitzWith (common : NNReal) (vector p.w i)) ∧
      Index.Complete Scalar.PiTwo (fun i => GAS (vector p.w i)) ∧
      ¬ ComputablePred (fun i => GAS (vector p.w i)) := by
  obtain ⟨p⟩ := exists_instance
  exact ⟨p,signed_program p.w,lipschitz p.w,completeness p⟩

end Plane.Interpolation.Uniform
