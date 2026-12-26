import Plane.SectorFan
import Plane.SectorReduction

/-! # Instability on a fan of analytic equilibrium curves -/

namespace Plane.Sector
open Set

variable {X : ℂ → ℂ} {R r : ℝ} {ι : Type} [Fintype ι] [Nonempty ι]
  (D : Reduction X R) (P : Fan ι r)

theorem Reduction.regions (hr : 0 < r) (hle : r ≤ R) (hp : P.Equilibria X) :
    ∃ K : P.Cut → Piece D.M.F r, ∀ i, (K i).S = P.region i ∧
      D.Oriented (P.region i) (K i).b := by
  refine Classical.axiomOfChoice (r := fun i (K : Piece D.M.F r) => K.S = P.region i ∧
    D.Oriented (P.region i) K.b) ?_
  intro i
  obtain ⟨v,hv,hu,he⟩ := P.excluded i
  exact D.piece hle (P.region_open i) (P.region_connected hr i).isPreconnected
    (fun z hz => (P.moving hp z).mp ⟨i,hz⟩) hv hu he

def Departure :=
  ∃ i : P.Cut, ∃ b, D.Oriented (P.region i) b ∧ Tail b (P.region i)

/-- An analytic curve of equilibria may itself support the limiting
orbit, even when there is no backward connection for X. -/
theorem Reduction.test (hr : 0 < r) (hle : r ≤ R) (hp : P.Equilibria X) :
    ¬ ODE.LS X ↔ Departure D P := by
  obtain ⟨K,hK⟩ := D.regions P hr hle hp
  have hd : Pairwise (fun i j => Disjoint (K i).S (K j).S) := by
    intro i j h
    rw [(hK i).1,(hK j).1]
    exact P.disjoint h
  have hz : X 0 = 0 := D.M.eq.self_of_nhds.symm.trans D.M.zero
  have hc (z : ℂ) (hb : ‖z‖ < r) (hn : D.M.F z ≠ 0) : ∃ i, z ∈ (K i).S := by
    rw [D.eq _ (hb.trans_le hle)] at hn
    obtain ⟨i,hi⟩ := P.cover hp hz z hb hn
    exact ⟨i,by rwa [(hK i).1]⟩
  rw [← D.M.ls,unstable_iff K hr hd hc D.M.reverses D.M.solves D.M.lip D.M.complete]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,_,(hK i).2,by rwa [← (hK i).1]⟩
  rintro ⟨i,b,hb,ht⟩
  refine ⟨i,?_⟩
  rwa [(hK i).1,D.unique (P.region_connected hr i).nonempty (hK i).2 hb]

end Plane.Sector
