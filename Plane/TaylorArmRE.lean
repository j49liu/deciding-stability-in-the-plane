import Plane.TaylorArmCode
import Plane.TaylorTipMarker

/-! # Compiling directional Taylor tests and detecting finite order -/
noncomputable section
namespace Plane.Foliate.TaylorArm
open Euler AlgebraicSeries
open TaylorAlg (dx_pr dy_pr add_pr mul_pr num_pr named_coord)
open TaylorTip (Entry entry_re entry_iff)
open Escape (coords)

section
variable {α : Type} [Primcodable α] {e s n : α → ℕ}

theorem jet_pr (he : Primrec e) (hs : Primrec s) (hn : Primrec n) (i : Fin 2) :
    Primrec (fun x => jet (e x) (s x) (n x) i) :=
  Primrec.nat_iterate (h := fun x => step (s x)) hn
    (TaylorShear.deriv_pr he (.const i) (.const 0))
    (add_pr.comp (dx_pr.comp .snd)
      (mul_pr.comp (dy_pr.comp .snd) (num_pr.comp (hs.comp .fst)))).to₂

theorem matrix_pr (he : Primrec e) (hs : Primrec s) (hn : Primrec n) (i : Fin 2) :
    Primrec (fun x => matrix (e x) (s x) (n x) i) :=
  add_pr.comp
    (mul_pr.comp (dx_pr.comp (jet_pr he hs hn i)) (jet_pr he hs (Primrec.succ.comp hn) 0))
    (mul_pr.comp (dy_pr.comp (jet_pr he hs hn i)) (jet_pr he hs (Primrec.succ.comp hn) 1))

private theorem zero_pr {c : α → Fin 2 → ℕ} (hc : ∀ i, Primrec (fun x => c x i)) :
    Primrec (fun x => zero (c x)) :=
  Primrec.list_cons.comp ((hc 0).pair (.const false))
    (Primrec.list_cons.comp ((hc 1).pair (.const false)) (.const []))

theorem clause_pr (he : Primrec e) (hs : Primrec s) (hn : Primrec n) :
    Primrec (fun x => clause (e x) (s x) (n x)) := by
  have hu := Primrec.succ.comp hn
  have hj := jet_pr he hs hu
  have hl := Primrec.list_flatMap
    (g := fun x j => zero (jet (e x) (s x) j)) (Primrec.list_range.comp hu)
    (zero_pr (c := fun z : α × ℕ => jet (e z.1) (s z.1) z.2)
      (jet_pr (he.comp .fst) (hs.comp .fst) .snd)).to₂
  have ha := zero_pr (c := fun x => matrix (e x) (s x) (n x)) (matrix_pr he hs hn)
  have hm := add_pr.comp (mul_pr.comp (hj 0) (hj 0)) (mul_pr.comp (hj 1) (hj 1))
  have hr := add_pr.comp (mul_pr.comp (.const (named_coord 0).choose) (hj 0))
    (mul_pr.comp (.const (named_coord 1).choose) (hj 1))
  exact Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp hl ha)
      (Primrec.list_cons.comp (hm.pair (.const true)) (.const [])))
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hu (.const 2)) (.const 1))
      (.const []) (Primrec.list_cons.comp (hr.pair (.const true)) (.const [])))
end

def Pick (e s m : ℕ) :=
  Entry (jet e s m 0) 0 0 0 ∨ Entry (jet e s m 1) 0 0 0

theorem pick_re : REPred (fun p : ℕ × ℕ × ℕ => Pick p.1 p.2.1 p.2.2) := by
  have hj := jet_pr (α := ℕ × ℕ × ℕ) .fst (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
  have ht (i : Fin 2) := entry_re (hj i) (.const 0) (.const 0) (.const 0)
  exact either (ht 0) (ht 1)

theorem pick_iff {X : ℂ → ℂ} {e s m : ℕ}
    (h : ∀ i, TaylorAlg.Named (jet e s m i) (comp (Sector.diff X (Chain.slope s) m) i)) :
    Pick e s m ↔ Sector.diff X (Chain.slope s) m 0 ≠ 0 := by
  let v := Sector.diff X (Chain.slope s) m 0
  have ht (i : Fin 2) : Entry (jet e s m i) 0 0 0 ↔ coords v i ≠ 0 := by
    obtain ⟨A,F,hc,hf,he⟩ := h i
    rw [entry_iff hc,← hf.center,he.self_of_nhds]
    simp [comp,Net.pointField,v]
  rw [Pick,ht,ht]
  constructor
  · rintro (h₀|h₁) hz
    · exact h₀ (by simp [v,hz])
    exact h₁ (by simp [v,hz])
  intro hv
  by_contra! hn
  apply hv
  apply coords.injective
  rw [map_zero]
  funext i
  fin_cases i
  · exact hn.1
  exact hn.2

end Plane.Foliate.TaylorArm
