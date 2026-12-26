import Plane.ArmTree
import Plane.ArmSearchRE

/-! # Certifying the recursive branch separately from the stopping test -/

noncomputable section
namespace Plane.Resolve.Arm
open Euler Euler.Net AlgebraicSeries BlowupJet Filter Topology
open Focal.Exact (algebraicNames)

def branchSplit (n : ℕ) (p : Node) :=
  query machine Zero p.1 0 0 ∧ ∃ m, OrderAt p.1 (false,false,0) m ∧
    ∃ t, Isolates.Valid machine p.1 m t ∧ sides (search n) p m t

theorem branchSplit_re : REPred (fun p : ℕ × Node => branchSplit p.1 p.2) := by
  have hy : REPred (fun z : ℕ × Node => search z.1 z.2) :=
    Foliate.iterate_re leaf_re (T := extendTree) (fun {_} => extendTree_re)
  apply both (query_re machine_re zero_re (Primrec.fst.comp .snd) (.const 0) (.const 0))
  apply enum_exists
  apply both (Euler.pre orderAt_re ((Primrec.fst.comp (Primrec.snd.comp .fst)).pair
    ((Primrec.const (false,false,0)).pair .snd)))
  apply enum_exists
  have hx := Primrec.fst.comp (Primrec.fst (α := (ℕ × Node) × ℕ) (β := ℕ))
  have hn := Primrec.fst.comp hx
  have hp := Primrec.snd.comp hx
  have hm := Primrec.snd.comp (Primrec.fst (α := (ℕ × Node) × ℕ) (β := ℕ))
  exact both (table_re machine_re (Primrec.fst.comp hp) hm .snd)
    (sides_re (Y := search) hy hn hp hm .snd)

variable {A : Jet} {F : GermMap} {p : Node}

theorem Data.branchSplit_iff (h : Data p A F) (n : ℕ) :
    branchSplit n p ↔ F 0 = 0 ∧ ∃ m, Order A m ∧
      ∀ s c, (s = true → c = 0) → ∃ G : GermMap,
        Expansion (child A m s c) G ∧
        (∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = z 0 ^ m • G z) ∧
        Level n (child A m s c) G (incident p.2.2 s c) := by
  constructor
  · rintro ⟨hz,m,ho,t,ht,hv,L,hL,hs⟩
    have ho := (program_order h.coef).mp ho
    refine ⟨h.exp.center.trans ((query_zero h.coef _ _).mp hz),m,ho,?_⟩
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
      have hl := (h.down ho hb hg hf).sound hv
      change Enough _ _ _ (Route.change (s,b,r) p.2.2) at hl
      rw [hb.inc,enough_some] at hl
      exact hl
    exact Stop.level (.inl (by rw [hg.center]; exact hx)) _
  rintro ⟨hz,m,ho,hs⟩
  obtain ⟨t,ht⟩ := table_exists h.coef m
  have hv (s : Bool) (r : ℕ) (hc : s = true → algebraicNames.val r = 0) :
      visit (search n) p s r := by
    obtain ⟨G,hg,hf,hn⟩ := hs s _ hc
    obtain ⟨b,hb⟩ := good hc
    refine ⟨b,hb,(h.down ho hb hg hf).complete ?_⟩
    change Enough _ _ _ (Route.change (s,b,r) p.2.2)
    rw [hb.inc,enough_some]
    exact hn
  obtain ⟨L,hL⟩ := cover_exists h.coef ht ho false
  exact ⟨(query_zero h.coef 0 0).mpr (h.exp.center.symm.trans hz),m,
    (program_order h.coef).mpr ho,t,ht,hv true _ (fun _ => Foliate.origin_eq),
    L,hL,fun i _ => hv false _ (by simp)⟩

end Plane.Resolve.Arm
