import Plane.IsolateEffective
import Plane.FoliateGridRE

/-!
# A finite certificate for the real roots of a univariate polynomial

Values at the nonnegative integers suffice to verify a proposed list
and to prove that a list exists. For existence, divide successively by
X, X − 1, X − 2, and so on. At each stage the next integer gives an
algebraic remainder and the later integers give algebraic values of the
quotient.
-/
noncomputable section
namespace Plane.Isolates.Level.Project
open Euler Polynomial
open Focal.Exact (algebraicNames Known)
open BlowupJet.Axis (Labels)

def Roots (m : ℕ) (f : ℝ → ℝ) (L : Labels) :=
  ∃ b : ℕ, BlowupRoots.test m f (read b) L

variable {m : ℕ} {f : ℝ → ℝ} {L : Labels}

theorem Roots.iff (h : Roots m f L) (hs : Shape m f) (x : ℝ) :
    f x = 0 ↔ ∃ r ∈ L, x = read r.1 ∧ read r.2 = 0 := by
  obtain ⟨p,hd,he⟩ := hs
  obtain rfl : p.eval = f := funext he
  obtain ⟨b,hb⟩ := h
  exact hb.roots hd x

theorem coeff_algebraic {p : ℝ[X]} {a : ℕ} (hd : p.natDegree ≤ m)
    (ha : ∀ i : ℕ, a ≤ i → IsAlgebraic ℚ (p.eval (i:ℝ))) :
    ∀ k, IsAlgebraic ℚ (p.coeff k) := by
  induction m generalizing p a with
  | zero =>
    have he : p = C (p.eval (a:ℝ)) := by
      have hu := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
      conv_rhs => rw [hu,eval_C]
      exact hu
    intro k
    rw [he,coeff_C]
    split
    · exact ha a le_rfl
    exact isAlgebraic_zero
  | succ m ih =>
    let q := p /ₘ (X - C (a:ℝ))
    have hq : q.natDegree ≤ m := by
      unfold q
      rw [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]
      omega
    have he : p = C (p.eval (a:ℝ)) + (X - C (a:ℝ)) * q := by
      rw [← modByMonic_X_sub_C_eq_C_eval]
      exact (modByMonic_add_div p (X - C (a:ℝ))).symm
    have hc := ha a le_rfl
    have ht : IsAlgebraic ℚ (a:ℝ) := isAlgebraic_natCast _
    have hv : ∀ i : ℕ, a+1 ≤ i → IsAlgebraic ℚ (q.eval (i:ℝ)) := by
      intro i hi
      have hn : (i:ℝ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show i ≠ a by omega))
      have hi' : q.eval (i:ℝ) = (p.eval (i:ℝ) - p.eval (a:ℝ)) / (i-a:ℝ) := by
        rw [eq_div_iff hn]
        have hx := congrArg (eval (i:ℝ)) he
        rw [eval_add,eval_C,eval_mul,eval_sub,eval_X,eval_C] at hx
        linarith
      rw [hi']
      apply mem_algebraicClosure_iff.mp
      exact (algebraicClosure ℚ ℝ).div_mem (mem_algebraicClosure_iff.mpr
        ((ha i (by omega)).sub hc)) (mem_algebraicClosure_iff.mpr
          ((show IsAlgebraic ℚ (i:ℝ) from isAlgebraic_natCast _).sub ht))
    have hh := ih hq hv
    intro k
    rw [he,sub_mul,coeff_add,coeff_sub,coeff_C_mul]
    apply IsAlgebraic.add
    · rw [coeff_C]
      split
      · exact hc
      exact isAlgebraic_zero
    apply IsAlgebraic.sub _ (ht.mul (hh _))
    cases k with
    | zero => rw [coeff_X_mul_zero]; exact isAlgebraic_zero
    | succ k => rw [coeff_X_mul]; exact hh _

theorem roots_exists (hs : Shape m f) (ha : ∀ i : ℕ, IsAlgebraic ℚ (f i))
    (hn : ∃ x, f x ≠ 0) : ∃ L, Roots m f L := by
  obtain ⟨p,hd,he⟩ := hs
  obtain rfl : p.eval = f := funext he
  obtain ⟨x,hx⟩ := hn
  have hp : p ≠ 0 := by intro he; simp [he] at hx
  obtain ⟨b,L,hb⟩ := BlowupRoots.exists_test hp hd
    (coeff_algebraic (a := 0) hd (fun i _ => ha i))
  exact ⟨L,b,hb⟩

theorem roots_re {α : Type} [Primcodable α] {m : α → ℕ} {f : α → ℝ → ℝ} {L : α → Labels}
    (hm : Primrec m) (hf : algebraicNames.Known (fun a : α × ℕ => f a.1 a.2))
    (hl : Primrec L) : REPred (fun a => Roots (m a) (f a) (L a)) := by
  unfold Roots
  apply enum_exists
  have hu := hm.comp (Primrec.fst (β := ℕ))
  have hw := hl.comp (Primrec.fst (β := ℕ))
  apply both (Primrec.nat_le.comp (Primrec.list_length.comp hw) hu).computablePred.to_re
  apply both ((Known.code algebraicNames .snd).ne_re (Known.zero _))
  apply enum_all (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) hu))
  apply ((hf.comp ((Primrec.fst.comp .fst).pair .snd)).pow (.const 2)).eq_re
  apply ((Known.code _ (Primrec.snd.comp .fst)).pow (.const 2)).mul
  apply Known.listProd (0,0) (hw.comp .fst)
  exact (((Known.nat _ (Primrec.snd.comp .fst)).sub
    (Known.code _ (Primrec.fst.comp .snd))).pow (.const 2)).add
      ((Known.code _ (Primrec.snd.comp .snd)).pow (.const 2))

end Plane.Isolates.Level.Project
