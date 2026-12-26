import Plane.TaylorAlgDefs

/-! # Partial differentiation of scalar Taylor programs -/
noncomputable section
namespace Plane.Foliate.TaylorAlg
open Euler Euler.Net Filter Topology
open AlgebraicSeries (Coefficients term)
open BlowupJet (machine machine_re compile compile_pr recode)
open Resolve (Expansion Jet)

def swap (z : Pt) : Pt := ![z 1,z 0]

def swapGraph : Isolates.Graph := fun e i j c => machine e j i c

theorem swapGraph_re : Isolates.Enumerable swapGraph := by
  have hm := machine_re
  unfold Isolates.Enumerable at hm
  have hp := Primrec.snd (α := ℕ) (β := ℕ × ℕ × Isolates.Coeff)
  have hq := Primrec.snd.comp hp
  have hx := Primrec.fst (α := ℕ) (β := ℕ × ℕ × Isolates.Coeff)
  have hd := Euler.pre hm (hx.pair ((Primrec.fst.comp hq).pair
    ((Primrec.fst.comp hp).pair (Primrec.snd.comp hq))))
  exact hd

def flip := compile swapGraph_re
def dy (e : ℕ) := TaylorShear.deriv e 0 1
def dx (e : ℕ) := flip (dy (flip e))

theorem flip_pr : Primrec flip := compile_pr swapGraph_re
theorem dy_pr : Primrec dy := TaylorShear.deriv_pr .id (.const 0) (.const 1)
theorem dx_pr : Primrec dx := flip_pr.comp (dy_pr.comp flip_pr)

variable {e : ℕ} {f : Pt → ℝ}

theorem Named.analytic (hf : Named e f) : AnalyticAt ℝ f 0 := by
  obtain ⟨A,F,_,ha,he⟩ := hf
  exact (((AlgebraicSeries.proj 0).analyticAt _).comp ha.analytic).congr he

theorem Named.flip (hf : Named e f) : Named (flip e) (fun z => f (swap z)) := by
  obtain ⟨A,F,hc,ha,he⟩ := hf
  have ht : Tendsto swap (𝓝 0) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact (continuous_apply 1).continuousAt
    exact (continuous_apply 0).continuousAt
  refine ⟨fun p => A (p.2,p.1),fun z => F (swap z),
    (recode swapGraph_re).mpr ⟨fun i j => hc.get j i,fun i j => hc.exactCoeff j i⟩,
    ?_,ht.eventually he⟩
  filter_upwards [ht.eventually ha] with z hz
  apply ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hz).congr_fun
  rintro ⟨i,j⟩
  simp [term,swap,mul_comm]

theorem Named.dy (hf : Named e f) :
    Named (dy e) (fun z => deriv (fun y => f ![z 0,y]) (z 1)) := by
  obtain ⟨A,F,hc,ha,he⟩ := hf
  obtain ⟨B,hb⟩ := BlowupLift.Taylor.of_analytic (TaylorShear.vertical_analytic ha 0 1)
  refine ⟨B,_,TaylorShear.deriv_coeff hc ha hb,hb,?_⟩
  filter_upwards [he.eventually_nhds] with z hz
  have ht : Tendsto (fun y => (![z 0,y] : Pt)) (𝓝 (z 1)) (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact tendsto_const_nhds
    exact tendsto_id
  have hh : (fun y => F ![z 0,y] 0) =ᶠ[𝓝 (z 1)] (fun y => f ![z 0,y]) := ht.eventually hz
  simpa [TaylorShear.vertical,iteratedDeriv_one] using hh.deriv_eq

theorem Named.dx (hf : Named e f) :
    Named (dx e) (fun z => deriv (fun x => f ![x,z 1]) (z 0)) := hf.flip.dy.flip

end Plane.Foliate.TaylorAlg
