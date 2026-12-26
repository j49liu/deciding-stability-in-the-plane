import Plane.ArmNode

/-! # The search simultaneously covers all real directions -/
noncomputable section
namespace Plane.Resolve.Arm
open Euler.Net AlgebraicSeries BlowupJet Filter Topology
open Focal.Exact (algebraicNames)

def Enough : ℕ → Jet → GermMap → Option Bool → Prop
  | 0 => Done
  | n+1 => fun A F a => Done A F a ∨ F 0 = 0 ∧ ∃ m, Order A m ∧
    ∀ s c, (s = true → c = 0) → ∃ G : GermMap,
      Expansion (child A m s c) G ∧
      (∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = z 0 ^ m • G z) ∧
      Level n (child A m s c) G (incident a s c)

variable {A : Jet} {F : GermMap} {p : Node} {n m : ℕ} {s b : Bool} {r : ℕ}

theorem enough_some : Enough n A F (some b) ↔ Level n A F b := by
  cases n <;> simp only [Enough,Level,Done,Stop,Option.some.injEq,incident]

theorem Data.complete (h : Data p A F) (hl : Enough n A F p.2.2) : search n p := by
  induction n generalizing p A F with
  | zero => exact h.leaf.mpr hl
  | succ n ih =>
    rw [search,Function.iterate_succ_apply',extendTree]
    rw [Enough] at hl
    rcases hl with hd|⟨hz,m,ho,hs⟩
    · exact .inl (h.leaf.mpr hd)
    obtain ⟨t,ht⟩ := table_exists h.coef m
    have hv (s : Bool) (r : ℕ) (hc : s = true → algebraicNames.val r = 0) :
        visit (search n) p s r := by
      obtain ⟨G,hg,hf,hn⟩ := hs s _ hc
      obtain ⟨b,hb⟩ := good hc
      refine ⟨b,hb,ih (h.down ho hb hg hf) ?_⟩
      change Enough _ _ _ (Route.change (s,b,r) p.2.2)
      rw [hb.inc,enough_some]
      exact hn
    obtain ⟨L,hL⟩ := cover_exists h.coef ht ho false
    exact .inr ⟨(query_zero h.coef 0 0).mpr (h.exp.center.symm.trans hz),m,
      (program_order h.coef).mpr ho,t,ht,hv true _ (fun _ => Foliate.origin_eq),
      L,hL,fun i _ => hv false _ (by simp)⟩

theorem Data.sound (h : Data p A F) (hc : search n p) : Enough n A F p.2.2 := by
  induction n generalizing p A F with
  | zero => exact h.leaf.mp hc
  | succ n ih =>
    rw [search,Function.iterate_succ_apply',extendTree] at hc
    rw [Enough]
    rcases hc with hd|⟨hz,m,ho,t,ht,hv,L,hL,hs⟩
    · exact .inl (h.leaf.mp hd)
    have ho := (program_order h.coef).mp ho
    refine .inr ⟨h.exp.center.trans ((query_zero h.coef _ _).mp hz),m,ho,?_⟩
    intro s c hr
    obtain ⟨G,hg,hf⟩ := h.exp.step ho s c
    refine ⟨G,hg,hf,?_⟩
    by_cases hx : child A m s c (0,0) = 0
    · obtain ⟨r,rfl,hu⟩ : ∃ r, c = algebraicNames.val r ∧ visit (search n) p s r := by
        cases s
        · obtain ⟨r,hm,he⟩ := hL.mem h.coef ht hx
          obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
          have hh := hs i hi
          rw [List.getD_eq_getElem _ _ hi] at hh
          exact ⟨_,he,hh⟩
        exact ⟨_,(hr rfl).trans Foliate.origin_eq.symm,hv⟩
      obtain ⟨b,hb,hv⟩ := hu
      have hl := ih (h.down ho hb hg hf) hv
      change Enough _ _ _ (Route.change (s,b,r) p.2.2) at hl
      rw [hb.inc,enough_some] at hl
      exact hl
    exact Stop.level (.inl (by rw [hg.center]; exact hx)) _

end Plane.Resolve.Arm
