import Plane.FoliateScan

/-! # A point in each interval of regular exceptional directions -/
noncomputable section
namespace Plane.Foliate.Grid
open Focal.Exact (algebraicNames)
open BlowupJet.Axis (Labels)
open Set

def cuts (L : Labels) : Set ℝ :=
  insert 0 ((fun r : ℕ × ℕ => algebraicNames.val r.1) '' {r | r ∈ L})

def points (w : List ℕ) : Set ℝ := algebraicNames.val '' {r | r ∈ w}

def Full (L : Labels) (w : List ℕ) :=
  ∀ a ∈ cuts L, a ∈ points w ∧ a-1 ∈ points w ∧ a+1 ∈ points w ∧
    ∀ b ∈ cuts L, (a+b)/2 ∈ points w

def Same (L : Labels) (x y : ℝ) :=
  ∀ a ∈ cuts L, (x < a ↔ y < a) ∧ (a < x ↔ a < y)

variable {L : Labels} {w : List ℕ} {x y : ℝ}

theorem finite (L : Labels) : (cuts L).Finite :=
  (L.finite_toSet.image _).insert _

theorem Full.sample (h : Full L w) (x : ℝ) : ∃ y ∈ points w, Same L x y := by
  by_cases hx : x ∈ cuts L
  · exact ⟨x,(h x hx).1,fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  let l := cuts L ∩ Iio x
  let r := cuts L ∩ Ioi x
  have cut (a : ℝ) (ha : a ∈ cuts L) : a ∈ l ∨ a ∈ r := by
    rcases lt_or_gt_of_ne (show a ≠ x by rintro rfl; contradiction) with h|h
    · exact .inl ⟨ha,h⟩
    · exact .inr ⟨ha,h⟩
  have good (y : ℝ) (h₁ : ∀ a ∈ l, a < y) (h₂ : ∀ a ∈ r, y < a) : Same L x y := by
    intro a ha
    rcases cut a ha with hl|hr
    · have ht : a < x := hl.2
      simp [ht,ht.not_gt,h₁ a hl,(h₁ a hl).not_gt]
    · have ht : x < a := hr.2
      simp [ht,ht.not_gt,h₂ a hr,(h₂ a hr).not_gt]
  by_cases hl : l.Nonempty
  · obtain ⟨a,ha,hu⟩ := ((finite L).inter_of_left (Iio x)).exists_maximalFor id l hl
    have hu' (z) (hz : z ∈ l) : z ≤ a := le_of_not_gt fun ht => ht.not_ge (hu hz ht.le)
    by_cases hr : r.Nonempty
    · obtain ⟨b,hb,hv⟩ := ((finite L).inter_of_left (Ioi x)).exists_minimalFor id r hr
      have hv' (z) (hz : z ∈ r) : b ≤ z := le_of_not_gt fun ht => ht.not_ge (hv hz ht.le)
      have hab : a < b := lt_trans (show a < x from ha.2) hb.2
      exact ⟨_,(h a ha.1).2.2.2 b hb.1,good _
        (fun z hz => by linarith [hu' z hz]) (fun z hz => by linarith [hv' z hz])⟩
    exact ⟨_,(h a ha.1).2.2.1,good _ (fun z hz => by linarith [hu' z hz])
      (fun z hz => (hr ⟨z,hz⟩).elim)⟩
  have hr : r.Nonempty := (cut 0 (mem_insert ..)).elim (fun h => (hl ⟨0,h⟩).elim)
    (fun h => ⟨0,h⟩)
  obtain ⟨b,hb,hv⟩ := ((finite L).inter_of_left (Ioi x)).exists_minimalFor id r hr
  have hv' (z) (hz : z ∈ r) : b ≤ z := le_of_not_gt fun ht => ht.not_ge (hv hz ht.le)
  exact ⟨_,(h b hb.1).2.1,good _ (fun z hz => (hl ⟨z,hz⟩).elim)
    (fun z hz => by linarith [hv' z hz])⟩

theorem named {x : ℝ} (h : x ∈ cuts L) : IsAlgebraic ℚ x := by
  rcases h with rfl|⟨r,_,rfl⟩
  · exact isAlgebraic_zero
  · exact (Focal.Exact.algebraic_range _).mp ⟨_,rfl⟩

theorem exists_full (L : Labels) : ∃ w, Full L w := by
  classical
  let C := cuts L
  let S := C ∪ (fun a => a-1) '' C ∪ (fun a => a+1) '' C ∪
    (fun p : ℝ × ℝ => (p.1+p.2)/2) '' (C ×ˢ C)
  have hc : C.Finite := finite L
  have hs : S.Finite := ((hc.union (hc.image _)).union (hc.image _)).union ((hc.prod hc).image _)
  have hn (x : ℝ) (hx : x ∈ S) : ∃ i, algebraicNames.val i = x := by
    apply (Focal.Exact.algebraic_range _).mpr
    rcases hx with ((h|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩)|⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    · exact named h
    · exact (named ha).sub isAlgebraic_one
    · exact (named ha).add isAlgebraic_one
    · have h : IsAlgebraic ℚ ((1:ℝ)/2) := by
        obtain ⟨n,hn⟩ := algebraicNames.rat (1/2)
        exact (Focal.Exact.algebraic_range _).mp ⟨n,by simpa using hn⟩
      simpa [div_eq_mul_inv] using ((named ha).add (named hb)).mul h
  choose! f hf using hn
  let w := (hs.image f).toFinset.toList
  have hw : S ⊆ points w := fun x hx =>
    ⟨f x,by simpa [w] using (show f x ∈ f '' S from ⟨_,hx,rfl⟩),hf x hx⟩
  refine ⟨w,fun a ha => ⟨hw (.inl (.inl (.inl ha))),hw (.inl (.inl (.inr ⟨_,ha,rfl⟩))),
    hw (.inl (.inr ⟨_,ha,rfl⟩)),fun b hb => hw (.inr ⟨(a,b),⟨ha,hb⟩,rfl⟩)⟩⟩
