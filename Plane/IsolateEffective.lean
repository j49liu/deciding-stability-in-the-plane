import Plane.IsolateKnown
import Plane.IsolateGuard

/-! # Enumeration of sector certificates over the real algebraic numbers -/
noncomputable section
namespace Plane.Isolates.Level
open Focal.Exact Euler

variable {α : Type} [Primcodable α] {p A B R : α → Code}
    {j x m b n T k d i l : α → ℕ}

theorem grid_re (hp : Primrec p) (hx : Primrec x) (hm : Primrec m) (hb : Primrec b) :
    REPred (fun a => Grid (p a) (read (x a)) (m a) (b a)) := by
  unfold Grid
  have hm' := Known.nat algebraicNames hm
  have hb' := Known.code algebraicNames hb
  refine both ((Known.zero _).lt_re hm') (both ((hb'.mul hm').eq_re (Known.one _)) ?_)
  apply enum_all (Primrec.succ.comp hm)
  exact ((bound_known hp).comp .fst).lt_re
    ((run_known (hp.comp .fst) (Known.code _ (hx.comp .fst))
      ((Known.nat _ .snd).mul (hb'.comp .fst))).mul (hm'.comp .fst))

theorem regular_re (hp : Primrec p) (hA : Primrec A) (hB : Primrec B) (hR : Primrec R)
    (hj : Primrec j) (hi : Primrec i) (hl : Primrec l) :
    REPred (fun a => Regular (p a) (A a) (B a) (R a) (j a) (i a) (l a)) := by
  have ht := Known.nat algebraicNames hi
  have hu := Known.nat algebraicNames hl
  have hh := (run_known hp ht hu).mul (run_known hA ht hu)
  have hh' := ((hu.mul ((Known.one _).sub hu)).mul (slope_known hp ht hu)).mul
    (run_known hB ht hu)
  exact (hh.add hh').eq_re ((ht.pow hj).mul (run_known hR ht (Known.zero _)))

theorem check_regular_re (hp : Primrec p) (hA : Primrec A) (hB : Primrec B)
    (hR : Primrec R) (hj : Primrec j) :
    REPred (fun a => CheckRegular (p a) (A a) (B a) (R a) (j a)) := by
  have hd : Primrec (fun a => count (p a) (A a) (B a) (R a) (j a) + 1) :=
    Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
        (weight_pr.comp hp) (weight_pr.comp hA)) (weight_pr.comp hB)) (weight_pr.comp hR))
        hj) (.const 2))
  unfold CheckRegular
  apply enum_all hd
  apply enum_all (hd.comp .fst)
  have hz : Primrec (fun a : (α × ℕ) × ℕ => a.1.1) := Primrec.fst.comp .fst
  exact regular_re (hp.comp hz) (hA.comp hz) (hB.comp hz) (hR.comp hz)
    (hj.comp hz) (Primrec.snd.comp .fst) .snd

theorem check_level_re (s : Side) (hn : Primrec n) (hT : Primrec T)
    (hk : Primrec k) (hp : Primrec p) :
    REPred (fun a => CheckLevel (squares s (n a) (T a)) (n a) (k a) (p a)) := by
  have hd := Primrec.succ.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) hn) (weight_pr.comp hp))
  unfold CheckLevel
  apply enum_all hd
  apply enum_all (hd.comp .fst)
  have hz : Primrec (fun a : (α × ℕ) × ℕ => a.1.1) := Primrec.fst.comp .fst
  have hi : Primrec (fun a : (α × ℕ) × ℕ => a.1.2) := Primrec.snd.comp .fst
  have hl : Primrec (fun a : (α × ℕ) × ℕ => a.2) := .snd
  have ht := Known.nat algebraicNames hi
  have hu := Known.nat algebraicNames hl
  have hv := Known.nat algebraicNames (Primrec.nat_add.comp (hk.comp hz) (.const 2))
  exact (run_known (hp.comp hz) ht hu).eq_re
    ((squares_known s (hn.comp hz) (hT.comp hz) ht hu).sub
      (hv.mul (ht.pow (Primrec.nat_mul.comp (.const 2) (hn.comp hz)))))

theorem verify_re (s : Side) (hn : Primrec n) (hT : Primrec T) (hk : Primrec k)
    (hp : Primrec p) (hA : Primrec A) (hB : Primrec B) (hR : Primrec R) (hj : Primrec j)
    (hx : Primrec x) (hm : Primrec m) (hb : Primrec b) :
    REPred (fun a => Verify (squares s (n a) (T a)) (n a) (k a) (p a) (A a) (B a)
      (R a) (j a) (x a) (m a) (b a)) := by
  have ht := Known.code algebraicNames hx
  have hh := (((bound_known hR).mul ht).pow (.const 2)).lt_re
    ((run_known hR (Known.zero _) (Known.zero _)).pow (.const 2))
  exact both (check_level_re s hn hT hk hp) (both (check_regular_re hp hA hB hR hj)
    (both ((Known.zero _).lt_re ht) (both (ht.lt_re (Known.one _))
      (both hh (grid_re hp hx hm hb)))))


abbrev Witness := ℕ × Code × Code × Code × Code × ℕ × ℕ × ℕ

theorem pass_re (s : Side) (hn : Primrec n) (hT : Primrec T) (hx : Primrec x) :
    REPred (fun a => Pass (squares s (n a) (T a)) (n a) (x a)) := by
  let P (a : α) (w : Witness) :=
    Verify (squares s (n a) (T a)) (n a) w.1 w.2.1 w.2.2.1 w.2.2.2.1
      w.2.2.2.2.1 w.2.2.2.2.2.1 (x a) w.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2
  apply (enum_exists (P := P) ?_).of_eq
  · intro a
    simp only [Pass,P,Prod.exists]
  have h₀ := Primrec.snd (α := α) (β := Witness)
  have h₁ := Primrec.snd.comp h₀
  have h₂ := Primrec.snd.comp h₁
  have h₃ := Primrec.snd.comp h₂
  have h₄ := Primrec.snd.comp h₃
  have h₅ := Primrec.snd.comp h₄
  have h₆ := Primrec.snd.comp h₅
  exact verify_re s (hn.comp .fst) (hT.comp .fst) (Primrec.fst.comp h₀)
    (Primrec.fst.comp h₁) (Primrec.fst.comp h₂) (Primrec.fst.comp h₃)
    (Primrec.fst.comp h₄) (Primrec.fst.comp h₅) (hx.comp .fst)
    (Primrec.fst.comp h₆) (Primrec.snd.comp h₆)

theorem sector_re (s : Side) (hn : Primrec n) (hT : Primrec T) (hd : Primrec d) :
    REPred (fun a => Sector s (n a) (T a) (d a)) := by
  unfold Sector
  apply enum_exists
  refine both ?_ (pass_re s (hn.comp .fst) (hT.comp .fst) .snd)
  exact (Known.one _).lt_re ((Known.code _ .snd).mul
    ((Known.nat _ (hd.comp .fst)).add (Known.one _)))

theorem guard_re (hn : Primrec n) (hT : Primrec T) (hd : Primrec d) :
    REPred (fun a => Guard (n a) (T a) (d a)) := by
  have hs (s : Side) := sector_re s hn hT hd
  apply (both (hs (false,false))
    (both (hs (false,true)) (both (hs (true,false)) (hs (true,true))))).of_eq
  intro a
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩ ⟨_|_,_|_⟩ <;> assumption
  · exact fun h => ⟨h _,h _,h _,h _⟩

end Plane.Isolates.Level
