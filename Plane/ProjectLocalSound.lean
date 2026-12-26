import Plane.ProjectLocalRE
import Plane.PoleProjectMargin

/-! # Local isolation from the first open radial interval -/
noncomputable section
namespace Plane.Isolates.Level.Project
open Set Foliate.Grid
open BlowupJet.Axis (Labels)
open Focal.Exact (algebraicNames algebraic_range)

variable {p : Code} {L : Labels} {i : ℕ}

theorem Small.same (h : Small L i) {x : ℝ} (hx : 0 < x) (ht : x ≤ read i) :
    Same L (read i) x := by
  intro a ha
  rcases ha with rfl|⟨v,hv,rfl⟩
  · simp [hx,hx.not_gt,h.1,h.1.not_gt]
  change (read i < read v.1 ↔ x < read v.1) ∧ (read v.1 < read i ↔ read v.1 < x)
  rcases h.2 v hv with hl|hl
  · have hb := hl.trans_lt hx
    have hc := hl.trans_lt h.1
    simp [hb,hc,hb.not_gt,hc.not_gt]
  have hb := ht.trans_lt hl
  simp [hb,hl,hb.not_gt,hl.not_gt]

theorem exists_small (L : Labels) : ∃ i, Small L i := by
  have h (l : Labels) : ∃ r : ℝ, 0 < r ∧ ∀ v ∈ l, read v.1 ≤ 0 ∨ r < read v.1 := by
    induction l with
    | nil => exact ⟨1,one_pos,by simp⟩
    | cons v l ih =>
      obtain ⟨r,hr,hh⟩ := ih
      rcases le_or_gt (read v.1) 0 with hv|hv
      · exact ⟨r,hr,by simpa using And.intro (Or.inl hv : read v.1 ≤ 0 ∨ r < read v.1) hh⟩
      refine ⟨min r (read v.1 / 2),lt_min hr (by positivity),?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact .inr ((min_le_right ..).trans_lt (half_lt_self hv))
      exact (hh w hw).imp_right ((min_le_left ..).trans_lt ·)
  obtain ⟨r,hr,hh⟩ := h L
  obtain ⟨q,hq,hq'⟩ := exists_pos_rat_lt hr
  obtain ⟨i,hi⟩ := algebraicNames.rat q
  change read i = (q:ℝ) at hi
  exact ⟨i,by rw [hi]; exact_mod_cast hq,fun v hv => (hh v hv).imp_right
    (fun hl => hi.trans_lt (hq'.trans hl))⟩


theorem LocalCheck.yes (h : LocalCheck p true) : Section p := by
  obtain ⟨q,d,E,n,A,B,r,L,i,hd,_,hb,hr,hi,hq⟩ := h
  refine ⟨_,hi.1,?_⟩
  intro t ht ht' u hu hz
  have hv := transport hb hr (hi.same ht ht'.le).symm hq u hu
  exact pow_ne_zero n hv ((hd t u).trans (by rw [hz,zero_mul]))

theorem LocalCheck.no (h : LocalCheck p false) : ¬ Section p := by
  obtain ⟨q,d,E,n,A,B,r,L,i,_,he,hb,hr,hi,hq⟩ := h
  obtain ⟨j,hj,hj'⟩ : ∃ j, read j ∈ unit ∧ run q (read i) (read j) = 0 := hq
  rintro ⟨s,hs,hh⟩
  obtain ⟨t,ht,hs'⟩ := exists_between (lt_min hs hi.1)
  refine transport hb hr (hi.same ht (lt_min_iff.mp hs').2.le) ?_ _ hj hj'
  intro u hu hz
  have ha := he t u
  rw [pow_one,hz,zero_mul] at ha
  exact hh _ ht (lt_min_iff.mp hs').1 u hu ha

theorem Edge.no (h : Edge p) : ¬ Section p := by
  rintro ⟨s,hs,hh⟩
  obtain ⟨t,ht,hs'⟩ := exists_between hs
  rcases h with h|h
  · exact hh t ht hs' _ (left_mem_Icc.mpr zero_le_one) (h t)
  exact hh t ht hs' _ (right_mem_Icc.mpr zero_le_one) (h t)

end Plane.Isolates.Level.Project
