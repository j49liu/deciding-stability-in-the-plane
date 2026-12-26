import Plane.RevisionSections

/-! # The sign-changing cycle count bounds both table predictions -/
noncomputable section
namespace Plane.AlgebraicSeries
open Return Return.Predictor Set Filter Topology Evolution.PolynomialChart LocalFlow

theorem monodromic_nested {d : ℕ} (u : Hilbert16.ODE.Uniform) (ho : OrderedCycles d) :
    TablePrediction d (nestedNumber d) := by
  obtain ⟨B,hB⟩ := raw_cycle_bound u d
  obtain ⟨h⟩ := table_names d
  obtain ⟨s,a,P,S,_,_,ha⟩ := h.interval
  let D (e : ℕ) := Monodromic (tableField d e)
  let f (e : ℕ) := original d (polynomialTable e)
  let T (e : ℕ) (he : D e) : AnalyticSection (f e) (P e) (a e) :=
    ((S.rays e he).analyticSection (S.field.solves e he) (ha e he)).unturn
  have ht (e : ℕ) (he : D e) : TransverseRay (T e he) :=
    returned (S.rays e he) (S.field.solves e he) (ha e he)
  have hd (e : ℕ) (he : D e) := (T e he).polynomial_count (hB (polynomialTable e))
  obtain ⟨L,hL,hl⟩ := S.signs false
  obtain ⟨R,hR,hr⟩ := S.signs true
  obtain ⟨G,hG,hc⟩ := flow_predictions f D P a (fun e => sample (a e))
    (fun e he => (T e he).toSection) (fun e he => sample_interval (T e he).germ.radius)
    (fun e he => sample_smaller (T e he).germ.radius) (fun e _ => sample_zero _)
    (fun e he => (hd e he).imp_right (fun h => (T e he).germ.no_small_fixed h.1))
    hL hR hl hr
  refine ⟨G,hG,fun e he => ?_⟩
  obtain ⟨hg,hb⟩ := hc e he
  obtain ⟨hf,hn⟩ := hb ((hd e he).imp_right And.left)
  have hv : ODE.Realizes (f e) (tableField d e) :=
    realizes_lip (raw_regular _ _).locallyLipschitz (raw_zero _ _)
  exact ⟨by simpa only [Correct,hv.ls,hv.las] using hg,hf,
    hn.trans (Nat.add_le_add_left ((ht e he).count ho hB) _)⟩

theorem all_tables_nested {d : ℕ} (u : Hilbert16.ODE.Uniform) (ho : OrderedCycles d) :
    AllTables d (nestedNumber d) :=
  all_tables_of_decisions (table_isolation d) (table_nonisolated d) (monodromic_nested u ho)

end Plane.AlgebraicSeries

namespace Plane.Return.Predictor
open Evolution.PolynomialChart

theorem nested_maximum (u : Hilbert16.ODE.Uniform) (d : ℕ) :
    IsGreatest (sizes d) (nestedNumber d) := by
  obtain ⟨B,hB⟩ := raw_cycle_bound u d
  have he : (sizes d).Nonempty := ⟨0,0,∅,⟨by simp,by simp⟩,by simp⟩
  have hb : BddAbove (sizes d) := ⟨B,fun _ hn => sizes_bound hB _ hn⟩
  exact ⟨Nat.sSup_mem he hb,fun _ hn => le_csSup hb hn⟩

theorem with_nested_bound {d N : ℕ} (u : Hilbert16.ODE.Uniform) (ho : OrderedCycles d)
    (hN : ∀ C A, ChainOfCycles d C A → A.ncard ≤ N) : AlgebraicSeries.AllTables d N := by
  obtain ⟨C,A,ha,he⟩ := (nested_maximum u d).1
  have hn : nestedNumber d ≤ N := he ▸ hN C A ha
  obtain ⟨G,hG,hg⟩ := AlgebraicSeries.all_tables_nested u ho
  exact ⟨G,hG,fun e => ⟨(hg e).1,(hg e).2.1,
    (hg e).2.2.trans (Nat.add_le_add_left hn _)⟩⟩

end Plane.Return.Predictor
