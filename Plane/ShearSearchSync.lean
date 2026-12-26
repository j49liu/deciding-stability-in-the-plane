import Plane.ShearSearchProgram

/-! # Synchronizing the two transforms at every legal direction -/

noncomputable section
namespace Plane.Foliate.Route
open Euler.Net AlgebraicSeries Filter Topology
open Resolve (Jet Expansion GermMap incident)
open Resolve.Arm (Ask.State branchSplit)
open Focal.Exact (algebraicNames)

variable {d : Data} {a : Option Bool} {v : ℕ → Pt → ℝ} {A B : Jet}
    {H F G : GermMap} {n m : ℕ} {s : Bool} {k : ℕ}

theorem zero_data (h : Resolve.Arm.Ask.State (node d a) B H v) :
    Resolve.Arm.Data (node d a) B H := by
  obtain ⟨N,he,hx⟩ := h.raw
  exact ⟨h.coef,h.exp,N,⟨v,h.system,he⟩,hx⟩

theorem Synced.nonzero (h : Synced d a v B H A F) : A ≠ 0 := by
  obtain ⟨j,hj⟩ := h.axis
  exact fun he => hj (congrFun he (0,j))

/-- The two divisions use the same chart and may remove different powers.
The first descends the zero set and the second transports the field. -/
theorem synced_down (hb : Resolve.Arm.Ask.State (node d a) B H v)
    (hr : Resolve.Exceptional a (pair d.2.2 v) F) (hl : Linked a H F)
    (hd : branchSplit n (node d a)) (hc : s = true → algebraicNames.val k = 0)
    (hs : Step A F s (algebraicNames.val k) m G) :
    ∃ B' H', Synced (next d s k) (some (incident a s (algebraicNames.val k)))
      (Chain.pullGenerators v s k) B' H' (child A s (algebraicNames.val k) m) G ∧
      Resolve.Level n B' H' (incident a s (algebraicNames.val k)) := by
  obtain ⟨_,t,ho,hh⟩ := ((zero_data hb).branchSplit_iff n).mp hd
  obtain ⟨H',he,ht,hg⟩ := hh s _ hc
  obtain ⟨b,hb'⟩ := Resolve.Arm.good hc
  have hu := hb.down ho hb' he ht
  have hp : Resolve.Arm.descend (node d a) s k b =
      node (next d s k) (some (incident a s (algebraicNames.val k))) := by
    unfold Resolve.Arm.descend
    rw [hb'.inc]
    rfl
  rw [hp] at hu
  refine ⟨_,H',⟨hu,hs.expansion,?_,hl.step hc ht hs,hs.leading.divide⟩,hg⟩
  exact raw_down (e := d.2.1) (p := d.2.2) (k := k) hb.system hr hc hs

end Plane.Foliate.Route
