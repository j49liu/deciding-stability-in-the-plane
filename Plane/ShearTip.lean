import Plane.ShearMark
import Plane.ShearDivide
import Plane.ShearJetShift

/-! # The signed test on the two sides of a marked graph -/
noncomputable section
namespace Plane.Foliate.Route
open Euler Euler.Net Filter Topology AlgebraicSeries
open Chain (Poly)
open BlowupJet (sign machine)
open Resolve (Jet GermMap Expansion)

def bothSides (z : Bool) (T : Bool → Prop) :=
  if z then T false ∨ T true else T false ∧ T true

def testSides (z : Bool) (Y : State → Prop) (x y r i : Bool) (k g : ℕ) :=
  bothSides z fun u => Y ((true,x,y,g),turn r false u (k-1),i,u)

def tip (z : Bool) (Y : State → Prop) (d : Data) (s : State) (Q : Poly) (a k : ℕ) (y : Bool) :=
  tangentTest d.2.1 Q a d.2.2 k y ∧
    testSides z Y s.1.2.1 y s.2.1 s.2.2.1 k
      (ShearJet.drop (ShearJet.recode s.1.2.2.2 d.2.1 Q a) k)

def LocalSearch (z : Bool) (Y : State → Prop) :=
  ∀ {A F}, Expansion A F → Alone F → ∀ b, Signed z Y A F b

variable {z b x y r i j : Bool} {Y : State → Prop} {F G H : GermMap} {A B C : Jet}
  {g a k e : ℕ} {Q : Poly} {P : Pt → ℝ} {ψ : ℝ → ℝ} {d : Data} {v : ℕ → Pt → ℝ}

theorem testSides_iff (hy : LocalSearch z Y)
    (hf : Expansion A F) (hg : Expansion C G) (hc : Coefficients machine g C)
    (ha : Alone G) (hp : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) (hk : 0 < k)
    (he : ∀ᶠ z in 𝓝 (0:Pt), sheared F ψ z = z 1 ^ k • G z)
    (hx : x = true ↔ Inv C false) (ht : y = true ↔ Inv C true) (r i j : Bool) :
    testSides z Y x y r i k g ↔ answer z (Incoming F (sign r) (region false i j)) := by
  have hu (u : Bool) : sign (turn r false u (k-1)) = sign r * sign u ^ k := by
    rw [turn_sign,BlowupJet.orientation,Nat.sub_add_cancel hk]
    simp [sign]
  rw [incoming_shear hf.analytic hg.analytic hp hz hk he]
  simp only [testSides,bothSides,hy hg ha true hc x y _ _ _ hx (fun _ => ht),hu]
  cases z <;> simp [answer]

theorem tip_iff (hy : LocalSearch z Y) (h : Synced d (some false) v B H A F)
    (hc : Coefficients machine e A) (hx : x = true ↔ Inv A false)
    (hq : Branch.Chart d.2.1 Q a v P ψ) (hw : Graph F ψ) (hk : Exact F ψ k) (r i j : Bool) :
    (∃ y, tip z Y d ((false,x,b,e),r,i,j) Q a k y) ↔
      answer z (Incoming F (sign r) (region false i j)) := by
  obtain ⟨G,C,hg,ha,he⟩ := hw.divide h.exp hq.curve hq.origin hk
  obtain ⟨U,hu⟩ := BlowupLift.Taylor.of_analytic
    (sheared_analytic h.exp.analytic hq.curve hq.origin)
  have hd := ShearJet.drop_coeff (ShearJet.coefficients hc h.exp hq hu) hu hg he
  have hx' := hx.trans (flags hq h.raw h.exp hg he).1.symm
  have hh := tangentTest_iff hq h.raw h.exp hg he
  have hs {y} (ht : y = true ↔ Inv C true) :=
    testSides_iff hy h.exp hg hd ha hq.curve hq.origin hk.1 he hx' ht r i j
  constructor
  · rintro ⟨y,h₁,h₂⟩
    exact (hs ((hh y).mp h₁)).mp h₂
  classical
  intro h₁
  exact ⟨decide (Inv C true),(hh _).mpr decide_eq_true_iff,(hs decide_eq_true_iff).mpr h₁⟩

end Plane.Foliate.Route
