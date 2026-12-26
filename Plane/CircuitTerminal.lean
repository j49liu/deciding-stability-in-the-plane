import Plane.FoliateLiftComplement

/-! # Terminal charts in the absence of characteristic trajectories -/
noncomputable section
namespace Plane.Foliate.Circuit
open Euler.Net AlgebraicSeries Resolve Filter Topology BlowupJet

def Quiet (F : Pt → Pt) (P : ℂ → Prop) :=
  ∀ r : ℝ, r ≠ 0 → ¬ Incoming F r P

variable {F : Pt → Pt} {A : Jet} {b i j : Bool} {P : ℂ → Prop}

theorem normal_zero (hf : Expansion A F) (ha : Alone F)
    (hq : Quiet F (region false i j)) : A (0,0) 0 = 0 := by
  by_contra ht
  have hn : A (0,0) ≠ 0 := fun h => ht (congrFun h 0)
  have he : Terminal A false := Or.inl ht
  let r := -(sign i * A (0,0) 0)
  have hr : r ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (sign_ne _) ht)
  apply hq r hr
  rw [incoming_sign hf ha hr he,SignTest,ite_eq_right hn]
  refine ⟨rfl,?_⟩
  have := sq_pos_of_ne_zero hr
  unfold r at *
  nlinarith only [this]

theorem free (hf : Expansion A F) (ha : Alone F) (ht : Terminal A false)
    (hq : Quiet F (region false i j)) : Inv A false ∧ A (0,0) 1 ≠ 0 := by
  have hn := normal_zero hf ha hq
  obtain ⟨hi,hd⟩ := (show A (0,0) 0 ≠ 0 ∨ Inv A false ∧ (A (0,0) ≠ 0 ∨ Diagonal A)
    from ht).resolve_left (not_ne_iff.mpr hn)
  refine ⟨hi,fun hy => ?_⟩
  have hz : A (0,0) = 0 := by funext k; fin_cases k <;> assumption
  have h (r : ℝ) (hr : r ≠ 0) := mt (incoming_sign (i := i) (j := j) hf ha hr ht).mpr (hq r hr)
  simp only [SignTest,hz,ite_true,Bool.false_eq_true,ite_false,not_or] at h
  have hu := h 1 one_ne_zero
  have hv := h (-1) (neg_ne_zero.mpr one_ne_zero)
  have hx : A (1,0) 0 = 0 := by linarith [hu.1,hv.1]
  have hg := graph_sign_neg (i := i) hf ha (hf.center.trans hz)
    ((hd.resolve_left (not_ne_iff.mpr hz)).resolve_left (not_ne_iff.mpr hx))
    (mul_ne_zero (neg_ne_zero.mpr (sign_ne i)) one_ne_zero)
  exact hv.2 ⟨hx,by rw [mul_neg]; exact hg.mp (fun q => hu.2 ⟨hx,q⟩)⟩

theorem saddle (hf : Expansion A F) (ha : Alone F) (ht : Terminal A true)
    (hi : Inv A false) (hj : Inv A true) (hq : Quiet F (region true i j)) :
    F 0 = 0 ∧ Diagonal A ∧
    (AxisSign A true (sign i) (sign i) ↔ ¬AxisSign A false (sign j) (sign j)) := by
  have hz : A (0,0) = 0 := by
    funext k
    fin_cases k
    · exact hi 0
    exact hj 0
  refine ⟨hf.center.trans hz,(ht.2.resolve_left (not_ne_iff.mpr hz)).2.2,?_⟩
  have h (r : ℝ) (hr : r ≠ 0) := mt (incoming_sign (i := i) (j := j) hf ha hr ht).mpr (hq r hr)
  have hp := h 1 one_ne_zero
  have hn := h (-1) (neg_ne_zero.mpr one_ne_zero)
  simp only [SignTest,hz,ite_true,mul_one,mul_neg,neg_neg] at hp hn
  have hx := axis_sign_neg hf ha hj (sign_ne i) (sign_ne i)
  have hy := axis_sign_neg hf ha hi (sign_ne j) (sign_ne j)
  rw [← hx,← hy] at hp
  tauto

end Plane.Foliate.Circuit
