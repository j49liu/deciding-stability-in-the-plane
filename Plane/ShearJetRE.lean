import Plane.ShearJetSample

/-! # An enumerable graph for shear coefficients -/
noncomputable section
namespace Plane.Foliate.ShearJet
open Euler Euler.Net Filter Topology AlgebraicSeries BlowupJet Finset
open Focal.Exact (algebraicNames Known)
open Isolates (atIndex Coeff at_pr)

def row (Y n s : ℕ) (k : Fin 2) :=
  ∑ j ∈ range (n+1), (s:ℝ)^j * vector (atIndex Y n j) k

def Check (e d n s Y : ℕ) :=
  ∃ T u w, Data e d n s T u w ∧
    sample T u w n 0 = row Y n s 0 ∧ sample T u w n 1 = row Y n s 1

def graph : Isolates.Graph := fun p i j c =>
  ∃ Y, atIndex Y (i+j) j = c ∧ ∀ s < i+j+1, Check p.unpair.1 p.unpair.2 (i+j) s Y

variable {α : Type} [Primcodable α] {T u w Y n s e d : α → ℕ}

theorem fits_re (hd : Primrec d) (hn : Primrec n) (hu : Primrec u) :
    REPred (fun x => Fits (d x) (n x) (u x)) := by
  apply enum_exists
  have hm := hn.comp (Primrec.fst (β := ℕ))
  have hv := hu.comp (Primrec.fst (β := ℕ))
  apply both (table_re Branch.graph_re (hd.comp .fst) (Primrec.nat_add.comp hm hm) .snd)
  apply both (Curve.powers_re hv hm)
  apply both ((Curve.entry_known hv (.const 1) (.const 0)).eq_re (Known.zero _))
  apply enum_all (Primrec.succ.comp hm)
  exact (Curve.value_known (Primrec.snd.comp .fst) (Known.one _) (hv.comp .fst)
    1 .snd).eq_re (Known.zero _)

theorem adjust_re (hu : Primrec u) (hs : Primrec s) (hn : Primrec n) (hw : Primrec w) :
    REPred (fun x => Adjust (u x) (s x) (n x) (w x)) := by
  apply both (Curve.powers_re hw hn)
  apply enum_all (Primrec.succ.comp hn)
  apply (Curve.entry_known (hw.comp .fst) (.const 1) .snd).eq_re
  exact (Curve.entry_known (hu.comp .fst) (.const 1) .snd).add
    (Known.ite (Primrec.eq.comp .snd (.const 1)) (Known.nat _ (hs.comp .fst)) (Known.zero _))

theorem data_re (he : Primrec e) (hd : Primrec d) (hn : Primrec n) (hs : Primrec s)
    (hT : Primrec T) (hu : Primrec u) (hw : Primrec w) :
    REPred (fun x => Data (e x) (d x) (n x) (s x) (T x) (u x) (w x)) := by
  have hm := Primrec.succ.comp hn
  exact both (table_re machine_re he (Primrec.nat_add.comp hm hm) hT)
    (both (fits_re hd hm hu) (adjust_re hu hs hm hw))

theorem sample_known (hT : Primrec T) (hu : Primrec u) (hw : Primrec w) (hn : Primrec n)
    (k : Fin 2) : algebraicNames.Known (fun x => sample (T x) (u x) (w x) (n x) k) := by
  fin_cases k
  · exact Curve.value_known hT (Known.one _) hw 0 hn
  apply (Curve.value_known hT (Known.one _) hw 1 hn).sub
  apply Known.sum (Primrec.succ.comp hn)
  have hi := Primrec.succ.comp (Primrec.snd (α := α) (β := ℕ))
  exact ((Curve.entry_known (hu.comp .fst) (.const 1) hi).mul (Known.nat _ hi)).mul
    (Curve.value_known (hT.comp .fst) (Known.one _) (hw.comp .fst) 0
      (Primrec.nat_sub.comp (hn.comp .fst) .snd))

theorem row_known (hY : Primrec Y) (hn : Primrec n) (hs : Primrec s) (k : Fin 2) :
    algebraicNames.Known (fun x => row (Y x) (n x) (s x) k) := by
  unfold row
  apply Known.sum (Primrec.succ.comp hn)
  apply ((Known.nat _ (hs.comp .fst)).pow .snd).mul
  have hv := at_pr.comp ((hY.comp (Primrec.fst (β := ℕ))).pair ((hn.comp .fst).pair .snd))
  fin_cases k
  · exact Known.code _ (Primrec.fst.comp hv)
  exact Known.code _ (Primrec.snd.comp hv)

theorem check_re (he : Primrec e) (hd : Primrec d) (hn : Primrec n)
    (hs : Primrec s) (hY : Primrec Y) :
    REPred (fun x => Check (e x) (d x) (n x) (s x) (Y x)) := by
  apply enum_exists
  apply enum_exists
  apply enum_exists
  have hx := Primrec.fst (α := (α × ℕ) × ℕ) (β := ℕ)
  have hy := Primrec.fst.comp hx
  have hz := Primrec.fst.comp hy
  have hT := Primrec.snd.comp hy
  have hu := Primrec.snd.comp hx
  have hh (k : Fin 2) := (sample_known hT hu .snd (hn.comp hz) k).eq_re
    (row_known (hY.comp hz) (hn.comp hz) (hs.comp hz) k)
  exact both (data_re (he.comp hz) (hd.comp hz) (hn.comp hz) (hs.comp hz) hT hu .snd)
    (both (hh 0) (hh 1))

theorem graph_re : Isolates.Enumerable graph := by
  unfold Isolates.Enumerable graph
  apply enum_exists
  have hx := Primrec.fst (α := ℕ × ℕ × ℕ × Coeff) (β := ℕ)
  have hp := Primrec.unpair.comp (Primrec.fst.comp hx)
  have hi := Primrec.snd.comp hx
  have hj := Primrec.snd.comp hi
  have hn := Primrec.nat_add.comp (Primrec.fst.comp hi) (Primrec.fst.comp hj)
  have ht := at_pr.comp (Primrec.snd.pair (hn.pair (Primrec.fst.comp hj)))
  apply both (Primrec.eq.comp ht (Primrec.snd.comp hj)).computablePred.to_re
  apply enum_all (Primrec.succ.comp hn)
  exact check_re (Primrec.fst.comp (hp.comp .fst)) (Primrec.snd.comp (hp.comp .fst))
    (hn.comp .fst) .snd (Primrec.snd.comp .fst)

end Plane.Foliate.ShearJet
