import Plane.CrossWitness
import Plane.CrossTracks
import Plane.CrossLiteral

/-! # Two simple crossings for every accepted input -/
noncomputable section
namespace Plane.Cross
open Scalar Real

structure Classified (U : ℕ → ℕ → Prop) (H : ℕ → ℝ → ℝ) : Prop extends Data U H where
  formula : Regular H
  literal : Literal H
  analytic : ∀ e, ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ x : ℝ, F x = H e x
  at_zero : ∃ m : ℕ, ∀ e, H e 0 = 36+16*m
  high : ∀ e, (∀ n, ¬ U e n) → ∀ t, 2 < H e t
  positive : ∀ e t, t ≤ 3 → 2 < H e t
  simple : ∀ e t, H e t = 1 → deriv (H e) t ≠ 0
  roots : ∃ B : ℕ → ℕ → ℝ → Prop,
    (∀ e t, H e t = 1 ↔ ∃ n, U e n ∧ B e n t) ∧
    (∀ e n, U e n → ∃ a b, a < b ∧ ∀ t, B e n t ↔ (t = a ∨ t = b)) ∧
    (∀ e n l t, B e n t → B e l t → n = l) ∧
    (∀ e n t, B e n t → max 3 (n:ℝ) < t)

variable {U : ℕ → ℕ → Prop}

theorem classified_exists (h : Enumerable U) : ∃ H, Classified U H := by
  obtain ⟨w⟩ := witness_exists h
  obtain ⟨D,L,s⟩ := exists_scale w.ring
  let H := height w.F D L
  let B (e n : ℕ) := Hit w.F D L e (w.code e n)
  let T (e n : ℕ) := Target L e (w.code e n) none
  have hr := height_regular w.ring D L
  have hex (e : ℕ) (t : ℝ) (ht : H e t ≤ 2) :
      ∃ n, U e n ∧ Close L e D (w.code e n) t := by
    obtain ⟨k,hk,hp,hc,_⟩ := near_target s (w.gap e) ht
    obtain ⟨n,hn,rfl⟩ := w.decode e k hp hk
    exact ⟨n,hn,(close_norm (by norm_num) hc).trans (by norm_num)⟩
  have hp (e : ℕ) (t : ℝ) (ht : H e t ≤ 2) : 3 < t := by
    linarith [(low_box s ht).1,s.large,Nat.cast_nonneg (α := ℝ) e]
  have ht (e n : ℕ) (t : ℝ) (ht : Close L e D (w.code e n) t) : |t-T e n| ≤ 1/2 := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply,path_zero] using
      (norm_le_pi_norm (path _ D t-Target L e (w.code e n)) none).trans ht
  have hl (e n : ℕ) (t : ℝ) (hB : B e n t) : max 3 (n:ℝ) < t := by
    have hi : (n:ℝ)+1 ≤ index L e (w.code e n) := by
      have hsum : w.code e n none ^ 2 ≤ ∑ i, w.code e n i ^ 2 :=
        Finset.single_le_sum (f := fun i => w.code e n i ^ 2) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ _)
      rw [w.label] at hsum
      exact_mod_cast (show n+1 ≤ index L e (w.code e n) by unfold index; nlinarith)
    have hj : (n:ℝ)+1 ≤ T e n := hi.trans
      (le_mul_of_one_le_left (by positivity) (by linarith [pi_gt_three]))
    exact max_lt (hp e t (hB.1.le.trans (by norm_num))) (by
      linarith [(abs_le.mp (ht e n t hB.2)).1])
  have ht' (e n : ℕ) (hn : U e n) : ∃ a b, a < b ∧ ∀ t, B e n t ↔ (t = a ∨ t = b) :=
    two_hits s w.ring (w.gap e) (w.code e n) (w.zero e n hn) (w.positive e n)
  refine ⟨H,⟨hr.smooth,?_,?_,?_⟩,hr,height_literal w.ring D L,hr.entire,
    ⟨Fintype.card (Option (Fin w.m)),fun e => origin D L _ (w.origin e)⟩,?_,
    fun e t ht => lt_of_not_ge (fun h => (hp e t h).not_ge ht),
    fun e t => simple s w.ring (w.gap e), B,?_,ht',?_,hl⟩
  · intro e n hn
    obtain ⟨a,b,_,he⟩ := ht' e n hn
    have ha := (he a).mpr (Or.inl rfl)
    exact ⟨a,(max_lt_iff.mp (hl _ _ _ ha)).2,ha.1⟩
  · intro e hfin
    obtain ⟨R,hR⟩ := (hfin.image (fun n => |T e n|)).bddAbove
    refine ⟨R+1, fun t ht' => ?_⟩
    by_contra! h
    obtain ⟨n,hn,hc⟩ := hex e t h
    have hm : |T e n| ≤ R := hR ⟨n,hn,rfl⟩
    linarith [abs_sub_abs_le_abs_sub t (T e n),ht e n t hc]
  · intro n
    obtain ⟨d,hd⟩ := (hr.iterate n).growth
    refine ⟨d,fun e => ?_⟩
    obtain ⟨C,hC,h⟩ := hd e
    exact ⟨C,hC,fun x _ => h x⟩
  · intro e hu t
    by_contra! h
    obtain ⟨n,hn,_⟩ := hex e t h
    exact hu n hn
  · intro e t
    constructor
    · intro h
      obtain ⟨n,hn,hc⟩ := hex e t (h.le.trans (by norm_num))
      exact ⟨n,hn,h,hc⟩
    · rintro ⟨_,_,hh⟩
      exact hh.1
  · intro e n l t hv hw
    have he := congrFun (close_eq hv.2 hw.2) none
    simpa [w.label] using he

theorem data_exists (h : Enumerable U) : ∃ H, Data U H := by
  obtain ⟨H,hH⟩ := classified_exists h
  exact ⟨H,hH.toData⟩

end Plane.Cross
