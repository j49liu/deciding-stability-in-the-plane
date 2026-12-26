import Plane.FocalDecision
import Plane.LocalQueryChain

/-! # Homogeneous jets from exact bivariate coefficient programs -/
noncomputable section
namespace Plane.Focal.Input
open Euler Euler.Net AlgebraicSeries
open Escape (coords)
open Exact (algebraicNames)
open Finset

abbrev Values := List Isolates.Coeff

def column (b : Bool) (v : Isolates.Coeff) := if b then v.2 else v.1

def entry (d : ℕ) (v : Values) (b : Bool) (i : ℕ) :=
  (d-i,column b (v.getD i (0,0)))

def rows (d : ℕ) (v : Values) : Exact.Jet :=
  ((List.range (d+1)).map (entry d v false),(List.range (d+1)).map (entry d v true))

theorem rows_pr : Primrec₂ rows := by
  have hh (b : Bool) : Primrec₂ (fun p : ℕ × Values => entry p.1 p.2 b) := by
    have hd := Primrec.fst.comp (Primrec.fst (α := ℕ × Values) (β := ℕ))
    have hv := (Primrec.list_getD (0,0)).comp
      (Primrec.snd.comp (Primrec.fst (α := ℕ × Values) (β := ℕ))) .snd
    cases b
    · exact ((Primrec.nat_sub.comp hd .snd).pair (Primrec.fst.comp hv)).to₂
    · exact ((Primrec.nat_sub.comp hd .snd).pair (Primrec.snd.comp hv)).to₂
  have hl := Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst (α := ℕ) (β := Values)))
  exact ((Primrec.list_map hl (hh false)).pair (Primrec.list_map hl (hh true))).to₂

def Offers (g : Isolates.Graph) (e i : ℕ) (q : Exact.Jet) :=
  ∃ v : Values, q = rows (i+1) v ∧ ∀ k < (i+1)+1, g e k (i+1-k) (v.getD k (0,0))

variable {g : Isolates.Graph}
private theorem line_re {α : Type} [Primcodable α] (hg : Isolates.Enumerable g)
    {e d : α → ℕ} {v : α → Values} (he : Primrec e) (hd : Primrec d) (hv : Primrec v) :
    REPred (fun a => ∀ k < d a + 1, g (e a) k (d a - k) ((v a).getD k (0,0))) := by
  have ht : Primrec (fun p : α × ℕ => (e p.1,p.2,d p.1-p.2,(v p.1).getD p.2 (0,0))) :=
    (he.comp .fst).pair (Primrec.snd.pair ((Primrec.nat_sub.comp (hd.comp .fst) .snd).pair
      ((Primrec.list_getD (0,0)).comp (hv.comp .fst) .snd)))
  exact enum_all (P := fun a k => g (e a) k (d a - k) ((v a).getD k (0,0)))
    (Primrec.succ.comp hd) (Euler.pre
      (P := fun p : ℕ × ℕ × ℕ × Isolates.Coeff => g p.1 p.2.1 p.2.2.1 p.2.2.2) hg ht)

def oracle (hg : Isolates.Enumerable g) : Exact.Oracle where
  gives := Offers g
  re := by
    unfold Offers
    apply enum_exists
    have ha := Primrec.fst (α := ℕ × ℕ × Exact.Jet) (β := Values)
    have hi := Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp ha))
    have hq := Primrec.snd.comp (Primrec.snd.comp ha)
    apply both (Primrec.eq.comp hq (rows_pr.comp hi .snd)).computablePred.to_re
    exact line_re hg (Primrec.fst.comp ha) hi .snd

def expansion (A : AlgebraicSeries.Index → Pt) : FormalMultilinearSeries ℝ ℂ ℂ :=
  coords.symm.toContinuousLinearMap.compFormalMultilinearSeries
    ((series A).compContinuousLinearMap coords.toContinuousLinearMap)

theorem has_expansion {A : AlgebraicSeries.Index → Pt} {F : ℂ → ℂ}
    (h : Resolve.Expansion A (pointField F)) : HasFPowerSeriesAt F (expansion A) 0 := by
  obtain ⟨r,C,hr,hm,hs⟩ := BlowupJet.near_majorant h
  have hx : HasFPowerSeriesAt (pointField F) (series A) (coords.toContinuousLinearMap 0) := by
    rw [map_zero]
    exact hm.expansion hr hs
  obtain ⟨r',h'⟩ := hx.compContinuousLinearMap
  have hu := coords.symm.toContinuousLinearMap.comp_hasFPowerSeriesOnBall h'
  refine (show HasFPowerSeriesAt _ (expansion A) 0 from ⟨_,hu⟩).congr ?_
  filter_upwards with z
  change coords.symm (pointField F (coords z)) = F z
  simp [pointField]

end Plane.Focal.Input
