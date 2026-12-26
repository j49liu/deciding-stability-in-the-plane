import Plane.PadSeriesIndex
import Plane.CubeUpper

/-! # Enumerating all Taylor indices in dimension n + 2 -/
noncomputable section
namespace Plane.Pad.Power
open Euler
variable {n : ℕ} {α β : Type} [Primcodable α] [Primcodable β]

theorem tuple_pr {g : α → Fin n → β} (h : ∀ i, Primrec fun x => g x i) : Primrec g :=
  Primrec.fin_curry.mpr ((Primrec.fin_curry₁ (f := Function.swap g)).mpr h).swap

theorem cons_pr {f : α → β} {g : α → Fin n → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => (Fin.cons (f x) (g x) : Fin (n+1) → β)) := by
  apply tuple_pr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using hf
  simpa only [Fin.cons_succ,id_eq] using Primrec.fin_app.comp hg (.const j)

private def grow (n : ℕ) : Multi n × ℕ ≃ Multi (n+1) where
  toFun v := (v.1.1,Fin.cons v.2 v.1.2)
  invFun v := ((v.1,Fin.tail v.2),v.2 0)
  left_inv v := by simp
  right_inv v := by simp

def enumerate : (n : ℕ) → ℕ ≃ Multi n
  | 0 => { toFun := fun k => (k.unpair,0)
           invFun := fun u => Nat.pair u.1.1 u.1.2
           left_inv := fun k => Nat.pair_unpair k
           right_inv := fun _ => Prod.ext (Nat.unpair_pair ..) (Subsingleton.elim _ _) }
  | n+1 => Nat.pairEquiv.symm.trans
      (((enumerate n).prodCongr (Equiv.refl ℕ)).trans (grow n))

theorem enumerate_succ (n k : ℕ) :
    enumerate (n+1) k = ((enumerate n k.unpair.1).1,
      Fin.cons k.unpair.2 (enumerate n k.unpair.1).2) := rfl

theorem enumerate_pr (n : ℕ) : Primrec (enumerate n) := by
  induction n with
  | zero => exact Primrec.unpair.pair (.const 0)
  | succ n ih =>
    have ht := ih.comp (Primrec.fst.comp .unpair)
    have hc := cons_pr (Primrec.snd.comp .unpair) (Primrec.snd.comp ht)
    exact (Primrec.fst.comp ht).pair hc

theorem degree_pr (n : ℕ) : Primrec (degree (n := n)) := by
  have ht (k : ℕ) : Primrec (fun u : Fin k → ℕ => ∑ j, u j) := by
    induction k with
    | zero =>
      simp only [Finset.univ_eq_empty,Finset.sum_empty]
      exact .const _
    | succ k ih =>
      simp only [Fin.sum_univ_succ]
      exact Primrec.nat_add.comp (Primrec.fin_app.comp .id (.const 0))
        (ih.comp (tuple_pr (fun i => Primrec.fin_app.comp .id (.const i.succ))))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.fst.comp .fst)
    (Primrec.snd.comp .fst)) ((ht n).comp .snd)

def cut : ℕ → ℕ → ℕ
  | 0, N => (N+1)^2
  | n+1, N => (max N (cut n N)+1)^2

theorem cut_pr (n : ℕ) : Primrec (cut n) := by
  induction n with
  | zero => exact Net.Series.pow_pr.comp Primrec.succ (.const 2)
  | succ n ih =>
    have hc := Net.Series.pow_pr.comp (Primrec.succ.comp (Primrec.nat_max.comp .id ih)) (.const 2)
    exact hc

theorem cut_le (n N k : ℕ) (h : cut n N ≤ k) : N ≤ degree (enumerate n k) := by
  have hh := Nat.pair_lt_max_add_one_sq k.unpair.1 k.unpair.2
  rw [Nat.pair_unpair] at hh
  induction n generalizing k with
  | zero =>
    rw [cut] at h
    have ht := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (h.trans_lt hh)
    change N ≤ k.unpair.1 + k.unpair.2 + ∑ _ : Fin 0, (0:ℕ)
    omega
  | succ n ih =>
    rw [cut] at h
    have ht := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (h.trans_lt hh)
    have he : degree (enumerate (n+1) k) = degree (enumerate n k.unpair.1) + k.unpair.2 := by
      rw [enumerate_succ]
      simp only [degree,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      omega
    rw [he]
    by_cases hu : N ≤ k.unpair.2
    · omega
    have hv := Nat.pair_lt_max_add_one_sq k.unpair.1.unpair.1 k.unpair.1.unpair.2
    rw [Nat.pair_unpair] at hv
    have hw := ih k.unpair.1 (by omega) hv
    omega

end Plane.Pad.Power
