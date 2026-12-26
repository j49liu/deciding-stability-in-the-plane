import Plane.ArmAlong
import Plane.ArmSearch

/-! # The two representations carried at each node -/
noncomputable section
namespace Plane.Resolve.Arm
open Euler.Net AlgebraicSeries BlowupJet Filter Topology
open Focal.Exact (algebraicNames)

variable {p : Node} {A : Jet} {F G : GermMap} {m n : ℕ} {a : Option Bool}
  {s b : Bool} {r : ℕ}

structure Data (p : Node) (A : Jet) (F : GermMap) : Prop where
  coef : Coefficients machine p.1 A
  exp : Expansion A F
  raw : ∃ N, Chain.Represents p.2.1 N ∧ Exceptional p.2.2 N F

def Done (A : Jet) (F : GermMap) (a : Option Bool) :=
  F 0 ≠ 0 ∨ a = some false ∧ ∃ m ψ, Mark A F m ψ

theorem Data.leaf (h : Data p A F) : Arm.leaf p ↔ Done A F p.2.2 := by
  obtain ⟨N,hN,hx⟩ := h.raw
  rw [Arm.leaf,Clear,query_nonzero h.coef,Done,h.exp.center]
  apply or_congr_right
  apply and_congr_right
  intro ha
  rw [ha] at hx
  constructor
  · rintro ⟨m,hm,hr,ht⟩
    obtain ⟨ψ,hψ,h0,hv,_⟩ := (hN.marked m).mp ht
    exact ⟨m,ψ,hm,(query_nonzero h.coef _ _).mp hr,hψ,h0,
      (hx.vanish_iff h.exp hψ h0 m).mp hv⟩
  rintro ⟨m,ψ,hψ⟩
  exact ⟨m,hψ.pos,(query_nonzero h.coef _ _).mpr hψ.regular,(hN.marked m).mpr
    ⟨ψ,hψ.analytic,hψ.zero,(hx.vanish_iff h.exp hψ.analytic hψ.zero m).mpr hψ.vanish,
      hψ.named h.exp hx⟩⟩

theorem Data.down (h : Data p A F) (ho : Order A m)
    (hb : Route.Good (s,b,r)) (hg : Expansion (child A m s (algebraicNames.val r)) G)
    (ht : ∀ᶠ z in 𝓝 (0:Pt), F (chart s (algebraicNames.val r) z) = z 0 ^ m • G z) :
    Data (descend p s r b) (child A m s (algebraicNames.val r)) G := by
  obtain ⟨N,hN,hx⟩ := h.raw
  refine ⟨program_step h.coef ho s r,hg,_,hN.pull s r,?_⟩
  change Exceptional (Route.change (s,b,r) p.2.2) _ _
  rw [hb.inc]
  exact hx.step hb.rule ht

theorem good (hc : s = true → algebraicNames.val r = 0) :
    ∃ b : Bool, Route.Good (s,b,r) :=
  ⟨decide (algebraicNames.val r = 0),fun hs => decide_eq_true (hc hs),decide_eq_true_iff⟩

end Plane.Resolve.Arm
