import Plane.AdaptDefs

/-! # The two linear charts at a resonant terminal point -/

noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries BlowupJet Finset
open Resolve (Jet Order)

variable {A : Jet} {b s : Bool} {c : ℝ} {m p q : ℕ} {t : ℝ}

structure Ratio (A : Jet) (p q : ℕ) (t : ℝ) : Prop where
  left : 0 < p
  right : 0 < q
  unit : t ≠ 0
  fst : A (1,0) 0 = p*t
  snd : A (0,1) 1 = q*t

theorem Ratio.first_ne (h : Ratio A p q t) : A (1,0) 0 ≠ 0 := by
  rw [h.fst]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr h.left.ne') h.unit

theorem Ratio.second_ne (h : Ratio A p q t) : A (0,1) 1 ≠ 0 := by
  rw [h.snd]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr h.right.ne') h.unit

theorem Ratio.order (h : Ratio A p q t) (hz : A (0,0) = 0) : Order A 1 := by
  refine ⟨?_,(1,0),rfl,fun he => h.first_ne (congrFun he 0)⟩
  rintro ⟨i,j⟩ hij
  change i + j < 1 at hij
  rw [show i = 0 by omega,show j = 0 by omega,hz]

theorem Resonant.product (h : Resonant A) : 0 < A (1,0) 0 * A (0,1) 1 := by
  obtain ⟨p,q,t,hp,hq,ht,ha,hd⟩ := h
  rw [ha,hd,mul_mul_mul_comm,← sq]
  positivity

private theorem incident (ht : Terminal A b) (hz : A (0,0) = 0) :
    Inv A false ∧ (b = true → Inv A true) := by
  cases b
  · rcases ht with hx|⟨hi,_⟩
    · exact (hx (congrFun hz 0)).elim
    exact ⟨hi,by simp⟩
  rcases ht.2 with hn|⟨hi,hj,_⟩
  · exact (hn hz).elim
  exact ⟨hi,fun _ => hj⟩

private theorem inherited (ht : Terminal A b) (hz : A (0,0) = 0)
    (hc : s = true → c = 0) (hl : Leading m (numerator s c A))
    (ho : old b s c = true) : Inv (child A s c m) true := by
  obtain ⟨hi,hj⟩ := incident ht hz
  cases s
  · simp [old] at ho
    obtain ⟨hb,rfl⟩ := ho
    exact (retained_inv_iff hl).mpr (hj hb)
  · obtain rfl := hc rfl
    exact (retained_inv_iff hl).mpr hi

private theorem first_linear (hi : Inv A false) (hc : s = true → c = 0) :
    child A s c 1 (1,0) 0 = (if s then -A (0,1) 1 else A (1,0) 0) := by
  have hx : A (0,1) 0 = 0 := hi 1
  cases s
  · norm_num [child,divide,numerator,pull,source,sign,first,second,
      sum_range_succ,Nat.choose,hx]
  · obtain rfl := hc rfl
    norm_num [child,divide,numerator,pull,source,sign,first,second,
      sum_range_succ,Nat.choose]

private theorem second_linear (hi : Inv A false) (hc : s = true → c = 0) :
    child A s c 1 (0,1) 1 = A (0,1) 1 - A (1,0) 0 := by
  have hx : A (0,1) 0 = 0 := hi 1
  cases s
  · norm_num [child,divide,numerator,pull,source,sign,first,second,
      sum_range_succ,Nat.choose,hx]
  · obtain rfl := hc rfl
    norm_num [child,divide,numerator,pull,source,sign,first,second,
      sum_range_succ,Nat.choose]

theorem Ratio.linear_ne (h : Ratio A p q t) (hi : Inv A false) (hc : s = true → c = 0) :
    child A s c 1 (1,0) 0 ≠ 0 := by
  rw [first_linear hi hc]
  split
  · exact neg_ne_zero.mpr h.second_ne
  exact h.first_ne

theorem Ratio.child_terminal (h : Ratio A p q t) (ht : Terminal A b) (hz : A (0,0) = 0)
    (hc : s = true → c = 0) (hl : Leading m (numerator s c A)) :
    Terminal (child A s c m) (old b s c) := by
  have he := inherited ht hz hc hl
  have ho := h.order hz
  have hn := h.linear_ne (incident ht hz).1 hc
  rcases hl.adj_order ho with rfl | rfl
  · have hi := (new_inv_iff hl ho).mpr rfl
    have hd : Diagonal (child A s c 1) := .inl hn
    cases hb : old b s c
    · exact .inr ⟨hi,.inr hd⟩
    exact ⟨.inl hi,.inr ⟨hi,he hb,hd⟩⟩
  · have hd : child A s c (1+1) (0,0) 0 ≠ 0 := hn
    cases hb : old b s c
    · exact .inl hd
    exact ⟨.inr (he hb),.inl (fun he => hd (congrFun he 0))⟩

/-- A further resonant point requires a strict subtraction. In particular
when p = q, every singular child has a zero eigenvalue. -/
theorem Ratio.decrease (h : Ratio A p q t) (ht : Terminal A b) (hz : A (0,0) = 0)
    (hc : s = true → c = 0) (hl : Leading m (numerator s c A))
    (hy : child A s c m (0,0) = 0) (hr : Resonant (child A s c m)) :
    ∃ p' q' t', p'+q' < p+q ∧ Ratio (child A s c m) p' q' t' := by
  have hi := (incident ht hz).1
  rcases hl.adj_order (h.order hz) with rfl | rfl
  swap
  · exact (h.linear_ne hi hc (congrFun hy 0)).elim
  have ha := first_linear hi hc
  have hd := second_linear hi hc
  rw [h.fst,h.snd] at ha hd
  have hp := h.left
  have hq := h.right
  have hg := hr.product
  rw [ha,hd] at hg
  cases s
  · have hlt : p < q := by
      by_contra! hn
      have hw : (0:ℝ) ≤ p * ((p:ℝ) - q) * t^2 :=
        mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hn)))
          (sq_nonneg _)
      simp only [Bool.false_eq_true,ite_false] at hg
      linarith only [hg,hw]
    refine ⟨p,q-p,t,by omega,h.left,by omega,h.unit,ha,?_⟩
    rw [Nat.cast_sub hlt.le,hd,sub_mul]
  · have hlt : q < p := by
      by_contra! hn
      have hw : (0:ℝ) ≤ q * ((q:ℝ) - p) * t^2 :=
        mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hn)))
          (sq_nonneg _)
      simp only [ite_true] at hg
      linarith only [hg,hw]
    refine ⟨q,p-q,-t,by omega,h.right,by omega,neg_ne_zero.mpr h.unit,?_,?_⟩
    · simpa [mul_neg] using ha
    rw [Nat.cast_sub hlt.le,hd]
    ring

end Plane.Foliate
