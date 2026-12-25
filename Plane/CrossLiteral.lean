import Plane.CrossGrowth

/-! # The syntax before differentiation
Only integer arithmetic, sine and exponential occur in the construction.
Cosine is needed only for closure under differentiation.
-/
noncomputable section
namespace Plane.Cross
open Real

inductive Literal : (ℕ → ℝ → ℝ) → Prop where
  | const (z : ℤ) : Literal (fun _ _ => (z:ℝ))
  | param : Literal (fun e _ => (e:ℝ))
  | var : Literal (fun _ x => x)
  | add {f g} (hf : Literal f) (hg : Literal g) : Literal (fun e x => f e x + g e x)
  | mul {f g} (hf : Literal f) (hg : Literal g) : Literal (fun e x => f e x * g e x)
  | sin {f} (h : Literal f) : Literal (fun e x => sin (f e x))
  | exp {f} (h : Literal f) : Literal (fun e x => exp (f e x))

namespace Literal
variable {f g : ℕ → ℝ → ℝ}

theorem nat (k : ℕ) : Literal (fun _ _ => (k:ℝ)) := by simpa using const k

theorem neg (h : Literal f) : Literal (fun e x => - f e x) := by
  simpa using (const (-1)).mul h

theorem sub (hf : Literal f) (hg : Literal g) : Literal (fun e x => f e x - g e x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : Literal f) (n : ℕ) : Literal (fun e x => f e x ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem of_ring {ι : Type} {Q : ℕ → (ι → ℝ) → ℝ} (h : Scalar.SineRing Q)
    {u : ι → ℕ → ℝ → ℝ} (hu : ∀ i, Literal (u i)) :
    Literal (fun e x => Q e (fun i => u i e x)) := by
  induction h with
  | const => exact const _
  | param => exact param
  | coord i => exact hu i
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | sin _ ih => exact ih.sin
end Literal

theorem height_literal {ι : Type} [Fintype ι] {F : ℕ → (Option ι → ℝ) → ℝ}
    (hF : Scalar.SineRing F) (D L : ℕ) : Literal (height F D L) := by
  have hn (i) : Literal (fun _ => Nest.step D i) := by
    induction i with
    | zero => exact .var
    | succ i ih => exact (Literal.var.pow D).mul ih.sin
  let u (i : Space ι) (_ : ℕ) (x : ℝ) := pack L (path ι D x) i
  have hu (i : Space ι) : Literal (u i) := by
    cases i with
    | none => exact .nat L
    | some i => exact hn (rank i)
  have hg (i) : Literal (fun e x => gate (steep ι) (u i e x)) := by
    simpa [gate] using (Literal.const 16).mul
      (((Literal.const 1).sub (((Literal.nat (steep ι)).mul (hu i)).exp)).exp)
  have hs (s : Finset ι) :
      Literal (fun e x => ∑ i ∈ s, gate (steep ι) (u (some (some (some i))) e x)) := by
    classical
    induction s using Finset.induction with
    | empty => simpa using Literal.const 0
    | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hg _).add ih
  exact ((Literal.of_ring (base_ring hF) hu).add (hs Finset.univ)).add ((hn (len ι)).pow 2)

end Plane.Cross
