import Plane.ShearSearchSync

/-! # The signed search for characteristics without an isolation promise -/

noncomputable section
namespace Plane.Foliate.Route
open Euler.Net AlgebraicSeries Filter Topology
open Resolve (Jet Expansion GermMap)
open Resolve.Arm (branchSplit)
open BlowupJet (machine sign)
open Focal.Exact (algebraicNames)

variable {d : Data} {b z : Bool} {v : ℕ → Pt → ℝ} {A B : Jet} {H F : GermMap}
    {L : Data × State → Prop} {n e : ℕ}

theorem branchSplit_or_stop (h : Resolve.Arm.Ask.State (node d (some b)) B H v) :
    Resolve.Level (n+1) B H b ↔ Resolve.Stop B H b ∨ branchSplit n (node d (some b)) := by
  rw [Resolve.Level,(zero_data h).branchSplit_iff]
  rfl

theorem run_correct (hc : Correct z L) (hs : Synced d (some b) v B H A F)
    (hl : Resolve.Level n B H b) :
    Signed z (fun p => run z L n ((n,d),p)) A F b := by
  induction n generalizing d b v B H A F with
  | zero =>
    intro e he x y r i j hx hy
    exact (hc hs he x y r i j hx hy).trans (and_iff_right hl)
  | succ n ih =>
    have hr (hd : branchSplit n (node d (some b))) :
        Signed z (fun p => walkExtra z (run z L n) advance ((n+1,d),p)) A F b := by
      choose m G ht using steps_nonzero hs.exp hs.nonzero
      apply walkExtra_iff hs.exp hs.nonzero ht
      intro s k hk
      obtain ⟨B',H',hs',hl'⟩ := synced_down hs.base hs.raw hs.linked hd hk (ht s _)
      exact ih hs' hl'
    intro e he x y r i j hx hy
    change run z L (n+1) ((n+1,d),(b,x,y,e),r,i,j) ↔ _
    rw [run,Function.iterate_succ_apply',extend]
    change L (d,(b,x,y,e),r,i,j) ∨ branchSplit n (node d (some b)) ∧
      walkExtra z (run z L n) advance ((n+1,d),(b,x,y,e),r,i,j) ↔ _
    rw [hc hs he x y r i j hx hy]
    constructor
    · rintro (⟨_,h⟩|⟨hd,h⟩)
      · exact h
      exact (hr hd he x y r i j hx hy).mp h
    intro h
    exact ((branchSplit_or_stop hs.base).mp hl).imp (fun ht => ⟨ht,h⟩)
      (fun hd => ⟨hd,(hr hd he x y r i j hx hy).mpr h⟩)

theorem root_iff (hc : Correct z L) (hv : Chain.System e v)
    (he : ∀ᶠ z in 𝓝 (0:Pt), ∀ k, F z k = Chain.value (fun i => v i z) (Chain.field e k))
    (hz : F 0 = 0) (hn : ¬ F =ᶠ[𝓝 0] 0) :
    (∃ n, root z L n e) ↔ answer z (Characteristic (complexify F)) := by
  have hh : Chain.Represents e F := ⟨v,hv,he⟩
  obtain ⟨A,ha,hf⟩ := hh.coefficients
  have ht : Coefficients machine (initial e).1 A := (BlowupJet.recode Chain.graph_re).mpr ha
  have hb : Resolve.Arm.Ask.State (node (initial e) none) A F v :=
    ⟨ht,hf,hv,F,he,.start _⟩
  have hne : A ≠ 0 := by
    rintro rfl
    exact hn (Chain.zero_expansion.mp hf)
  have hr : Resolve.Exceptional none (pair (initial e).2.2 v) F := pair_root he
  have hu (n : ℕ) (hd : branchSplit n (node (initial e) none)) :
      startExtra z (run z L n) advance ((n+1,initial e),(initial e).1) ↔
        answer z (Characteristic (complexify F)) := by
    choose m G hs using steps_nonzero hf hne
    apply startExtra_iff ht hf hne hz hs
    intro s k hk
    obtain ⟨B,H,hs',hl⟩ := synced_down hb hr (.start _) hd hk (hs s _)
    exact run_correct hc hs' hl
  constructor
  · rintro ⟨n,hd,hs⟩
    exact (hu n hd).mp hs
  intro h
  obtain ⟨m,n,ho,hs⟩ := Resolve.resolve hf hne
  have hd : branchSplit n (node (initial e) none) :=
    ((zero_data hb).branchSplit_iff n).mpr ⟨hz,m,ho,hs⟩
  exact ⟨n,hd,(hu n hd).mpr h⟩

theorem search (z : Bool) (L : Data × State → Prop) (hl : REPred L) (hc : Correct z L) :
    ∃ P : ℕ → Prop, REPred P ∧ ∀ {e F}, Chain.Represents e F → F 0 = 0 →
      (¬ F =ᶠ[𝓝 0] 0) → (P e ↔ answer z (Characteristic (complexify F))) := by
  refine ⟨_,root_re z hl,?_⟩
  rintro e F ⟨v,hv,he⟩ hz hn
  exact root_iff hc hv he hz hn

end Plane.Foliate.Route
