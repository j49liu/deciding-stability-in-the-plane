import Plane.Approx
import Plane.Exact

/-! # Primitive recursive derivative bounds for Cartesian expressions -/
noncomputable section
namespace Plane.Approx
open Euler.Net Finset
open scoped ContDiff

variable {f g : ℕ → Pt → ℝ}

theorem Bounds.add (hf : Bounds f) (hg : Bounds g) :
    Bounds (fun e p => f e p + g e p) := by
  obtain ⟨hF,F,hf,hf'⟩ := hf
  obtain ⟨hG,G,hg,hg'⟩ := hg
  refine ⟨fun e => (hF e).add (hG e),_,Primrec.nat_add.comp hf hg,?_⟩
  intro e R n x hx
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  change ‖iteratedFDeriv ℝ n (f e + g e) x‖ ≤ _
  rw [iteratedFDeriv_add ((hF e).of_le hn) ((hG e).of_le hn),Pi.add_apply,Nat.cast_add]
  exact (norm_add_le ..).trans (add_le_add (hf' e R n x hx) (hg' e R n x hx))

theorem Bounds.sub (hf : Bounds f) (hg : Bounds g) :
    Bounds (fun e p => f e p - g e p) := by
  obtain ⟨hF,F,hf,hf'⟩ := hf
  obtain ⟨hG,G,hg,hg'⟩ := hg
  refine ⟨fun e => (hF e).sub (hG e),_,Primrec.nat_add.comp hf hg,?_⟩
  intro e R n x hx
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  change ‖iteratedFDeriv ℝ n (f e - g e) x‖ ≤ _
  rw [iteratedFDeriv_sub ((hF e).of_le hn) ((hG e).of_le hn),Pi.sub_apply,Nat.cast_add]
  exact (norm_sub_le ..).trans (add_le_add (hf' e R n x hx) (hg' e R n x hx))

private theorem sum_nat_pr {α : Type} [Primcodable α] {h : α → ℕ → ℕ} {N : α → ℕ}
    (hn : Primrec N) (hh : Primrec (fun a : α × ℕ => h a.1 a.2)) :
    Primrec (fun a => ∑ k ∈ range (N a), h a k) := by
  have ht := Primrec.nat_rec (f := fun _ : α => (0:ℕ)) (.const _)
    (g := fun a p => p.2 + h a p.1)
    (Primrec.nat_add.comp (Primrec.snd.comp .snd)
      (hh.comp (Primrec.fst.pair (Primrec.fst.comp .snd)))).to₂
  apply (ht.comp .id hn).of_eq
  intro a
  generalize N a = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,← ih]
    rfl

private abbrev Args := ℕ × ℕ × ℕ

private def productBound (F G : Args → ℕ) (u : Args) : ℕ :=
  ∑ i ∈ range (u.2.2+1), u.2.2.choose i * F (u.1,u.2.1,i) * G (u.1,u.2.1,u.2.2-i)

private theorem productBound_pr {F G : Args → ℕ} (hf : Primrec F) (hg : Primrec G) :
    Primrec (productBound F G) := by
  have hn : Primrec (fun u : Args => u.2.2) := Primrec.snd.comp .snd
  have he : Primrec (fun u : Args × ℕ => u.1.1) := Primrec.fst.comp .fst
  have hr : Primrec (fun u : Args × ℕ => u.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp .fst)
  unfold productBound
  apply sum_nat_pr (Primrec.succ.comp hn)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Jet.choose.comp (hn.comp .fst) .snd)
    (hf.comp (he.pair (hr.pair .snd))))
    (hg.comp (he.pair (hr.pair (Primrec.nat_sub.comp (hn.comp .fst) .snd))))

theorem Bounds.mul (hf : Bounds f) (hg : Bounds g) :
    Bounds (fun e p => f e p * g e p) := by
  obtain ⟨hF,F,hf,hf'⟩ := hf
  obtain ⟨hG,G,hg,hg'⟩ := hg
  refine ⟨fun e => (hF e).mul (hG e),_,productBound_pr hf hg,?_⟩
  intro e R n x hx
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  apply (norm_iteratedFDeriv_mul_le (hF e) (hG e) x hn).trans
  simp only [productBound,Nat.cast_sum,Nat.cast_mul]
  apply sum_le_sum
  intro i _
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hf' e R i x hx) (by positivity))
    (hg' e R (n-i) x hx) (norm_nonneg _) (by positivity)

theorem coord_bounds (i : Fin 2) : Bounds (fun _ p => p i) := by
  let L : Pt →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact norm_le_pi_norm x i
  refine ⟨fun _ => L.contDiff,fun u => u.2.1+1,
    Primrec.succ.comp (Primrec.fst.comp .snd),?_⟩
  intro e R n x hx
  change ‖iteratedFDeriv ℝ n L x‖ ≤ ((R+1:ℕ):ℝ)
  rw [Nat.cast_add,Nat.cast_one]
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact ((norm_le_pi_norm x i).trans hx).trans (le_add_of_nonneg_right zero_le_one)
  | succ n =>
    have he : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
    rw [← norm_iteratedFDeriv_fderiv,he]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact hL.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    | succ n =>
      rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
      positivity

end Plane.Approx
