import Plane.BlowupJetOrder
import Plane.ProbeEither

/-!
# Exact finite data for a centered point blow-up

Every coefficient in row n uses the input table through total degree
n. The computations use only binomial coefficients and algebraic arithmetic.
-/
noncomputable section
namespace Plane.BlowupJet
open Euler.Net AlgebraicSeries Finset Focal.Exact
open Isolates (Table Coeff Graph Valid atIndex at_pr)

def read (T : Table) (p : Index) := vector (atIndex T (p.1+p.2) p.1)

variable {g : Graph} {A : Index → Pt} {e N T : ℕ}

theorem table_exists (h : Coefficients g e A) (n : ℕ) : ∃ T, Valid g e n T := by
  choose q hq using h.get
  let t : List Coeff := List.ofFn fun j : Fin ((n+1)^2) =>
    q j.val.unpair.2 (j.val.unpair.1 - j.val.unpair.2)
  refine ⟨Encodable.encode t,fun k hk i hi => ?_⟩
  have hlt : Nat.pair k i < (n+1)^2 := (Nat.pair_lt_max_add_one_sq k i).trans_le
    (Nat.pow_le_pow_left (Nat.succ_le_succ (max_le (by omega) (by omega))) 2)
  have hh : atIndex (Encodable.encode t) k i = q i (k-i) := by
    simp only [atIndex,Isolates.row,Encodable.encodek,t,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left hlt,
      Option.getD_some,Nat.unpair_pair]
  rw [hh]
  exact hq _ _

theorem read_eq (h : Coefficients g e A) (ht : Valid g e N T) (p : Index)
    (hp : p.1+p.2 ≤ N) : read T p = A p := by
  have hv := ht (p.1+p.2) (by omega) p.1 (by omega)
  simpa [read] using h.exactCoeff _ _ _ hv

theorem pull_read (h : Coefficients g e A) (ht : Valid g e N T) (s : Bool) (c : ℝ)
    (n j : ℕ) (hn : n ≤ N) : pull s c (read T) (n,j) = pull s c A (n,j) := by
  apply sum_congr rfl
  intro i hi
  rw [read_eq h ht _ ((source_degree _ (Nat.le_of_lt_succ (mem_range.mp hi))).trans_le hn)]

theorem raw_read (h : Coefficients g e A) (ht : Valid g e N T) (a s : Bool) (c : ℝ)
    (n j : ℕ) (hn : n ≤ N) : raw a s c (read T) (n,j) = raw a s c A (n,j) := by
  cases a
  · exact pull_read h ht s c n j hn
  simp [raw,numerator,pull_read h ht s c n j hn,pull_read h ht s c (n-1) j (by omega),
    pull_read h ht s c n (j-1) hn]

theorem table_re {α : Type} [Primcodable α] (hg : Isolates.Enumerable g)
    {e k t : α → ℕ} (he : Primrec e) (hk : Primrec k) (ht : Primrec t) :
    REPred (fun a => Isolates.Valid g (e a) (k a) (t a)) := by
  unfold Isolates.Valid
  apply Euler.enum_all (Primrec.succ.comp hk)
  apply Euler.enum_all (Primrec.succ.comp .snd)
  have hz : Primrec (fun a : (α × ℕ) × ℕ => a.1.1) := Primrec.fst.comp .fst
  have hi : Primrec (fun a : (α × ℕ) × ℕ => a.1.2) := Primrec.snd.comp .fst
  have hq := Isolates.at_pr.comp ((ht.comp hz).pair (hi.pair .snd))
  unfold Isolates.Enumerable at hg
  have hn := Euler.pre hg ((he.comp hz).pair (Primrec.snd.pair
    ((Primrec.nat_sub.comp hi .snd).pair hq)))
  exact hn

section
variable {α : Type} [Primcodable α] {t n j c : α → ℕ} {s a : α → Bool}

theorem read_known (ht : Primrec t) {p : α → Index} (hp : Primrec p) (b : Fin 2) :
    algebraicNames.Known (fun x => read (t x) (p x) b) := by
  have hv := at_pr.comp (ht.pair ((Primrec.nat_add.comp (Primrec.fst.comp hp)
    (Primrec.snd.comp hp)).pair (Primrec.fst.comp hp)))
  fin_cases b
  · exact Known.code _ (Primrec.fst.comp hv)
  · exact Known.code _ (Primrec.snd.comp hv)

theorem pull_known (hs : Primrec s) (hc : Primrec c) (ht : Primrec t)
    (hn : Primrec n) (hj : Primrec j) (b : Fin 2) :
    algebraicNames.Known (fun x =>
      pull (s x) (algebraicNames.val (c x)) (read (t x)) (n x,j x) b) := by
  simp only [pull,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Known.sum (Primrec.succ.comp hn)
  have hd : Primrec (fun x : α × ℕ => n x.1 - x.2) := Primrec.nat_sub.comp (hn.comp .fst) .snd
  have hp : Primrec (fun x : α × ℕ => source (s x.1) (n x.1) x.2) :=
    Primrec.ite (Primrec.eq.comp (hs.comp .fst) (.const true)) (Primrec.snd.pair hd) (hd.pair .snd)
  have hb := Known.nat algebraicNames (Jet.choose.comp .snd (hj.comp .fst))
  have hv := (Known.code algebraicNames (hc.comp .fst)).pow
    (Primrec.nat_sub.comp .snd (hj.comp .fst))
  exact (hb.mul hv).mul (read_known (ht.comp .fst) hp b)

private theorem proj_known (hs : Primrec s) (hc : Primrec c) (ht : Primrec t)
    (hn : Primrec n) (hj : Primrec j) (b : Bool → Fin 2) :
    algebraicNames.Known (fun x =>
      pull (s x) (algebraicNames.val (c x)) (read (t x)) (n x,j x) (b (s x))) := by
  have hp := Known.ite (Primrec.eq.comp hs (.const true))
    (pull_known hs hc ht hn hj (b true)) (pull_known hs hc ht hn hj (b false))
  convert hp using 1
  funext x
  cases s x <;> rfl

theorem numerator_known (hs : Primrec s) (hc : Primrec c) (ht : Primrec t)
    (hn : Primrec n) (hj : Primrec j) (b : Fin 2) :
    algebraicNames.Known (fun x =>
      numerator (s x) (algebraicNames.val (c x)) (read (t x)) (n x,j x) b) := by
  have h₁ : algebraicNames.Known (fun x => sign (s x)) :=
    Known.ite (Primrec.eq.comp hs (.const true)) (Known.one _).neg (Known.one _)
  fin_cases b
  · exact h₁.mul (Known.ite (Primrec.eq.comp hn (.const 0)) (Known.zero _)
      (proj_known hs hc ht (Primrec.nat_sub.comp hn (.const 1)) hj first))
  · exact h₁.mul (((proj_known hs hc ht hn hj second).sub
      ((Known.code _ hc).mul (proj_known hs hc ht hn hj first))).sub
        (Known.ite (Primrec.eq.comp hj (.const 0)) (Known.zero _)
          (proj_known hs hc ht hn (Primrec.nat_sub.comp hj (.const 1)) first)))

theorem raw_known (ha : Primrec a) (hs : Primrec s) (hc : Primrec c) (ht : Primrec t)
    (hn : Primrec n) (hj : Primrec j) (b : Fin 2) :
    algebraicNames.Known (fun x =>
      raw (a x) (s x) (algebraicNames.val (c x)) (read (t x)) (n x,j x) b) := by
  have hp := Known.ite (Primrec.eq.comp ha (.const true))
    (numerator_known hs hc ht hn hj b) (pull_known hs hc ht hn hj b)
  convert hp using 1
  funext x
  cases a x <;> rfl

end
end Plane.BlowupJet
