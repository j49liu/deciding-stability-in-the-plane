import Plane.JetProduct
import Plane.ReturnInterpolation
import Plane.OneCircle

/-! # Rational Taylor programs for the interpolation lemma
The coefficient program operates on signed rational codes. Neither
the construction nor the cutoff consults a halting oracle.
-/
noncomputable section
namespace Plane.Interpolation
open Plane.Jet Filter Topology Metric
variable {R : ℕ → ℕ → Prop} (w : Schedule R)

theorem term_vanish (k m : ℕ) (hm : k ≤ m) : jet (term w m) k = 0 := by
  by_cases ht : w.test m
  · let f (z : ℂ) := (m.factorial : ℂ)⁻¹ * C (site m) z
    have hf : Differentiable ℂ f := (differentiable_const _).mul (entire _)
    have he : term w m = f * (fun z => z^(2*m+1)) := by
      funext z
      simp only [term,ht,ite_true,Pi.mul_apply,f,div_eq_mul_inv,pow_succ,pow_mul]
      ring
    rw [he]
    apply Jet.mul_vanish hf (by fun_prop)
    intro j hj
    rw [jet,iteratedDeriv_fun_pow_zero,ite_eq_right (by omega : j ≠ 2*m+1),Nat.cast_zero]
  · have he : term w m = fun _ => 0 := by funext z; simp [term,ht]
    rw [he,jet,iteratedDeriv_const]
    simp

def partialSum (n : ℕ) (z : ℂ) := ∑ t ∈ Finset.range n, term w t z

theorem series_jet (k : ℕ) : jet (A w) k = jet (partialSum w k) k := by
  have hu : TendstoUniformlyOn (partialSum w) (A w) atTop (ball 0 1) :=
    tendstoUniformlyOn_tsum_nat (f := term w)
      (((Real.summable_pow_div_factorial (1^2)).mul_right 1).mul_right (cap 1))
      (fun i z hz => term_bound w (mem_ball_zero_iff.mp hz).le i)
  have hd (n : ℕ) : Differentiable ℂ (partialSum w n) :=
    Differentiable.fun_sum fun i _ => (term_data w).entire _
  apply Jet.stable (jet_limit hd hu k) k
  intro m hm
  have he : partialSum w (m+1) = partialSum w m + term w m := by
    funext z
    simp [partialSum,Finset.sum_range_succ]
  simp only [he,jet,iteratedDeriv_add (Jet.smooth (hd m)).contDiffAt
    (Jet.smooth ((term_data w).entire m)).contDiffAt]
  exact add_eq_left.mpr (term_vanish w k m hm)

theorem A_data {α : Type} [Primcodable α] : Known (fun _ : α => A w) := by
  have hf := ((term_data w).comp (Primrec.snd (α := α) (β := ℕ))).sum
  refine ⟨fun _ => series_entire w,?_⟩
  simp only [series_jet]
  exact hf.data.comp ((Primrec.fst.pair .snd).pair .snd)

theorem fixed_data : Known (fun _ : Unit => fixed w) := I_data.add (A_data w)

theorem profile_data : Known (extension w) := by
  have hz : Known fun _ : ℕ => fun z : ℂ => z := by
    simpa using Known.mono (α := ℕ) (.const 1)
  have he := (Known.one.add (hz.exp fun _ => rfl).neg).exp (fun _ => by simp)
  have hs : Exact (fun e : ℕ => (2:ℂ)^e) := by
    simpa using Exact.nat power_two
  have ha := (A_data w).scale hs
  have hi := I_data (α := ℕ)
  unfold extension
  simpa only [sub_eq_add_neg,sq] using he.mul ((hi.mul hi).add (ha.mul ha))

open Majorant Plane.Return.Tail
/-- Exact coefficient access and a primitive-recursive absolute tail cutoff
for every natural disk. The coefficient encoding is defined by Jet.readQ. -/
structure TaylorData {α : Type} [Primcodable α] (F : α → Fn) : Prop where
  entire : ∀ a, Differentiable ℂ (F a)
  exactCoeff : Exact (fun p : α × ℕ => coeff (F p.1) p.2)
  tail : ∃ b : α × ℕ × ℕ → ℕ, Primrec b ∧ ∀ a n p N,
    b (a,n,p) ≤ N → TailBound (F a) n p N

theorem fixed_program : TaylorData (fun _ : Unit => fixed w) :=
  ⟨(fixed_data w).entire,(fixed_data w).coeff,
    fun p => fixedN p.2.1 p.2.2,
    fixedN_pr.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd),
    fun _ _ _ _ h => fixed_tail w h⟩

theorem profile_program : TaylorData (extension w) :=
  ⟨(profile_data w).entire,(profile_data w).coeff,
    fun p => profileN p.1 p.2.1 p.2.2,profileN_pr,fun _ _ _ _ h => profile_tail w h⟩

theorem one_circle_program :
    ∃ p : Instance, TaylorData (extension p.w) ∧
      Index.Complete Scalar.PiTwo (fun e => ODE.GAS (p.F e)) ∧
      ¬ ComputablePred (fun e => ODE.GAS (p.F e)) := by
  obtain ⟨p⟩ := exists_instance
  exact ⟨p,profile_program p.w,p.complete,p.undecidable⟩

end Plane.Interpolation
