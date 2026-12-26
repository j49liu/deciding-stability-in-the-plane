import Plane.SectorField
import Plane.ArmPick
import Plane.ArmQueryJet
import Plane.ArmQuery
import Plane.MarkAttraction

/-! # A decision procedure for the invariant boundary obstruction -/
noncomputable section
namespace Plane.Chain
open Euler Euler.Net Filter Topology AlgebraicSeries Search
open Escape (coords)

def armAnswer (b : Bool) (e : ℕ) :=
  (b = false ∧ Witness e (field e 0) ∧ Witness e (field e 1)) ∨
    ∃ p : ℕ × ℕ, Pick e p.1 p.2 ∧ queryAnswer b (pad e,Arm.code (pad e) p.1 p.2)

theorem armAnswer_re (b : Bool) : REPred (armAnswer b) := by
  have yes (k : Fin 2) := Euler.pre (witness_re equal_re) (Primrec.id.pair (field_pr .id k))
  apply either (both (Primrec.eq.comp (.const b) (.const false)).computablePred.to_re
    (both (yes 0) (yes 1)))
  apply enum_exists
  apply both pick_re
  have hp := pad_pr.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ))
  exact Euler.pre (queryAnswer_re b)
    (hp.pair (Arm.code_pr hp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)))

variable {e : ℕ} {X : ℂ → ℂ}

theorem Input.analytic (h : Input e X) : AnalyticAt ℝ X 0 := by
  have ht : AnalyticAt ℝ (pointField X) (coords 0) := by
    rw [map_zero]
    exact h.1.analytic
  simpa [pointField,Function.comp_def] using
    ((coords.symm.analyticAt _).comp (ht.comp (coords.analyticAt (0:ℂ))))

theorem Input.nonzero_of_pick (h : Input e X) {s m : ℕ} (hp : Pick e s m) :
    ¬ X =ᶠ[𝓝 0] 0 := by
  intro he
  apply h.1.pick h.analytic hp
  have ht : Tendsto (fun u : ℝ => (0:ℂ) + u • slope s) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ => (0:ℂ) + u • slope s) := by fun_prop
    simpa using hc.tendsto 0
  have H : (fun u : ℝ => X (0 + u • slope s)) =ᶠ[𝓝 0] (fun _ => (0:ℂ)) := ht.eventually he
  rw [Sector.diff,H.iteratedDeriv_eq m]
  suffices ∀ n, iteratedDeriv n (fun _ : ℝ => (0:ℂ)) 0 = 0 from this m
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ',show deriv (fun _ : ℝ => (0:ℂ)) = fun _ : ℝ => 0 by
      ext; simp]
    exact ih

theorem Input.armAnswer_iff (h : Input e X) (b : Bool) :
    armAnswer b e ↔ (b = true ↔ Sector.ArmTest X) := by
  have hh (s m : ℕ) (hp : Pick e s m) :
      queryAnswer b (pad e,Arm.code (pad e) s m) ↔ (b = true ↔ Sector.ArmTest X) := by
    have hn := h.nonzero_of_pick hp
    obtain ⟨v,hv,he⟩ := h.1
    have hi := Arm.code_iff hv he h.analytic h.2 hn (h.1.pick h.analytic hp)
    rw [hv.pad.queryAnswer_iff (padded_field he) (mt Arm.point_zero.mp hn),← hi]
    rfl
  rw [armAnswer,represents_zero h.1,Arm.point_zero]
  constructor
  · rintro (⟨rfl,hz⟩ | ⟨⟨s,m⟩,hp,hq⟩)
    · exact ⟨by simp,fun ht => (ht.nonzero hz).elim⟩
    exact (hh s m hp).mp hq
  intro hb
  by_cases hz : X =ᶠ[𝓝 0] 0
  · have hn : b ≠ true := fun ht => (hb.mp ht).nonzero hz
    exact .inl ⟨by simpa using hn,hz⟩
  obtain ⟨s,m,hp⟩ := h.1.pick_exists hz
  exact .inr ⟨(s,m),hp,(hh s m hp).mpr hb⟩

variable {D : ℕ → Prop} {V : ℕ → ℂ → ℂ}

/-- No factorization, nonvanishing promise, or order bound is supplied. -/
theorem arm_test (h : ∀ e, D e → Input e (V e)) :
    DecidesOn D (fun e => Sector.ArmTest (V e)) := by
  apply race (armAnswer_re true) (armAnswer_re false)
  intro e he
  simp [(h e he).armAnswer_iff]


/-- The only nonisolated inputs still requiring an interior orbit
test are those for which the boundary obstruction is absent. -/
theorem nonisolated_decision_iff (h : ∀ e, D e → Input e (V e))
    (hi : ∀ e, D e → ¬ Cycle.Isolated (V e)) :
    DecidesOn D (fun e => ODE.LS (V e)) ↔
      DecidesOn (fun e => D e ∧ ¬ Sector.ArmTest (V e))
        (fun e => Characteristic (-V e)) := by
  have hs (e : ℕ) (he : D e) := Sector.stable (h e he).analytic (h e he).2 (hi e he)
  constructor
  · intro hd
    apply Foliate.complement_on (restrict_decision hd (fun _ he => he.1))
    intro e he
    simp [hs e he.1,he.2]
  intro hd
  apply by_decision (arm_test h)
  · exact negative fun e he hy => ((hs e he.1).mp hy).2 he.2
  apply Foliate.complement_on hd
  intro e he
  simp [hs e he.1,he.2]

theorem ls_decision_iff (h : ∀ e, D e → Input e (V e)) :
    DecidesOn D (fun e => ODE.LS (V e)) ↔
      DecidesOn (fun e => D e ∧ Monodromic (V e)) (fun e => ODE.LS (V e)) ∧
      DecidesOn (fun e => (D e ∧ ¬ Cycle.Isolated (V e)) ∧ ¬ Sector.ArmTest (V e))
        (fun e => Characteristic (-V e)) := by
  have hi := nonisolated_decision_iff (V := V) (D := fun e => D e ∧ ¬ Cycle.Isolated (V e))
    (fun e he => h e he.1) (fun _ he => he.2)
  constructor
  · intro hd
    exact ⟨restrict_decision hd (fun _ he => he.1),hi.mp (restrict_decision hd (fun _ he => he.1))⟩
  rintro ⟨hm,hc⟩
  apply by_decision (isolation h) _ (hi.mpr hc)
  apply by_decision (monodromy (fun e he => h e he.1))
  · exact restrict_decision hm (fun _ he => ⟨he.1.1,he.2⟩)
  exact (off_monodromy (fun e he => h e he.1.1) (fun _ he => he.1.2) (fun _ he => he.2)).1

end Plane.Chain
