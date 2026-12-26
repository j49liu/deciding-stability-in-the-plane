import Plane.ReflectGerm

/-! # Center recognition and the two stability problems on a promise domain -/
noncomputable section
namespace Plane.Focal.Input
open AlgebraicSeries Euler.Net Filter Topology
open Exact (algebraicNames)
open Return.Rotation (reflect)

def Strict (D : ℕ → Prop) (F : ℕ → ℂ → ℂ) :=
  Upper REPred D (fun e => ¬ ODE.LS (F e)) ∧ Upper REPred D (fun e => ODE.LAS (F e))

def Decisions (D : ℕ → Prop) (F : ℕ → ℂ → ℂ) :=
  Strict D F ∧ Search.CenterReductions D (fun e => ODE.LS (F e))
    (fun e => ODE.LAS (F e)) (fun e => Center (F e))

variable {g : Isolates.Graph} {D : ℕ → Prop} {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ}

theorem strict (hg : Isolates.Enumerable g) (h : ∀ e, D e → Admits g e (F e)) :
    Strict D F := by
  classical
  choose! X hx he using fun e hd => model (h e hd)
  obtain ⟨L,R,hl,hr,ha⟩ := algebraicNames.uniform_series (oracle hg) hx
    (fun e hd => representative hg (h e hd) (he e hd))
  have hh (e : ℕ) (hd : D e) :
      (ODE.LS (X e) ↔ ODE.LS (F e)) ∧ (ODE.LAS (X e) ↔ ODE.LAS (F e)) := by
    obtain ⟨p,hp,_⟩ := representative hg (h e hd) (he e hd)
    exact LocalQuery.congr hp.analyticAt (hx e hd).zero (he e hd)
  exact ⟨⟨R,hr,fun e hd => (ha e hd).2.trans (not_congr (hh e hd).1)⟩,
    ⟨L,hl,fun e hd => (ha e hd).1.trans (hh e hd).2⟩⟩

/-- Neither the semidecisions nor the reductions use a convergence radius. -/
theorem decisions (hg : Isolates.Enumerable g) (h : ∀ e, D e → Admits g e (F e))
    (hs : Computable s) (hv : ∀ e, D e → D (s e))
    (he : ∀ e, D e → F (s e) =ᶠ[𝓝 0] reflect (F e)) : Decisions D F := by
  have ha := strict hg h
  have hc (e) (hd : D e) := criteria hg (h e hd) (he e hd)
  exact ⟨ha,Search.center_reductions ha.1 ha.2 hs hv (fun _ _ h => h.1)
    (fun i hi => (hc i hi).1) (fun i hi => (hc i hi).2.1) (fun i hi => (hc i hi).2.2)⟩

theorem taylor (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Guess.Untailed g e A (pointField (F e)))
    (hl : ∀ e, D e → Linear (F e)) : Strict D F := by
  apply strict hg
  intro e he
  obtain ⟨A,ha⟩ := h e he
  have hz := ha.zero
  simp only [pointField,map_zero,EmbeddingLike.map_eq_zero_iff] at hz
  exact ⟨hz,hl e he,A,ha.toCoefficients,ha.represents⟩

end Plane.Focal.Input
