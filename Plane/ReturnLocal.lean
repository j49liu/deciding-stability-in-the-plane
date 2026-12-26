import Plane.ReturnHilbert

/-!
# The local nonaccumulation hypothesis suffices

No information is needed about cycles outside a neighborhood of zero,
or about zeros of the displacement accumulating at the outer endpoint.
-/

namespace Plane.Return.Predictor
open Filter Set Topology Scalar

variable {E : Type*} [NormedAddCommGroup E] {f : Evolution E} {P : ℝ → ℝ} {a : ℝ}

/-- A neighborhood of zero contains no whole isolated periodic orbit. -/
def NoSmallIsolated (f : Evolution E) : Prop :=
  ∃ ε > (0:ℝ), ∀ C ∈ LimitCycles f, ¬ C ⊆ Metric.ball 0 ε

theorem AnalyticSection.local_alternative (s : AnalyticSection f P a) (hf : NoSmallIsolated f) :
    (∀ r ∈ Ioo 0 a, P r = r) ∨ Near (fun r => P r ≠ r) := by
  by_cases hc : ∀ r ∈ Ioo 0 a, P r = r
  · exact .inl hc
  obtain ⟨ε,hε,hf⟩ := hf
  obtain ⟨δ,hδ,hs⟩ := s.arcs ε hε
  refine .inr ⟨min δ a,lt_min hδ s.germ.radius,?_⟩
  intro r hr he
  obtain ⟨hd,ha⟩ := lt_min_iff.mp hr.2
  have hr' : r ∈ Ioo 0 a := ⟨hr.1,ha⟩
  have hi : ∀ᶠ t in 𝓝[≠] r, P t ≠ t := by
    rcases (s.analytic r hr').eventually_eq_or_eventually_ne analyticAt_id with h|h
    · have hh := s.analytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
        isPreconnected_Ioo hr' h
      exact (hc fun _ hy => hh hy).elim
    exact h
  have hc' := s.toSection.limit_cycle s.no_earlier
    (s.toSection.tubes_of_projection s.no_earlier s.projection s.ray_cont s.through_zero)
    ⟨hr',he⟩ hi
  apply hf _ hc'
  rintro _ ⟨t,ht,_,rfl⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact (s.toSection.bounded_orbit (r := r)
    (fun n => by rw [Function.iterate_fixed he]; exact hr')
    (fun n => by rw [Function.iterate_fixed he]; exact ⟨hr.1,hd⟩) hs t ht).2

theorem local_predictions
    (f : ℕ → Evolution E) (D : ℕ → Prop) (P : ℕ → ℝ → ℝ) (a : ℕ → ℝ)
    (s : ∀ e, D e → AnalyticSection (f e) (P e) (a e))
    (hf : ∀ e, D e → NoSmallIsolated (f e))
    {L R : ℕ → ℕ → Prop} (hl : Enumerable L) (hr : Enumerable R)
    (hin : ∀ e, D e → ∀ j, L e j ↔ P e (sample (a e) j) < sample (a e) j)
    (hout : ∀ e, D e → ∀ j, R e j ↔ sample (a e) j < P e (sample (a e) j)) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
      ∀ᶠ n in atTop, Correct (f e).LS (f e).LAS (G e n) := by
  obtain ⟨G,hG,h⟩ := flow_predictions f D P a (fun e => sample (a e))
    (fun e he => (s e he).toSection) (fun e he => sample_interval (s e he).germ.radius)
    (fun e he => sample_smaller (s e he).germ.radius) (fun e _ => sample_zero _)
    (fun e he => (s e he).local_alternative (hf e he)) hl hr hin hout
  exact ⟨G,hG,fun e he => (h e he).1⟩

end Plane.Return.Predictor
