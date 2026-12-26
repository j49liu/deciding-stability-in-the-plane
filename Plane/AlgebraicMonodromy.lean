import Plane.AlgebraicSeries
import Plane.SlitPolynomial

/-! # Monodromic equilibria from exact algebraic Taylor data

A characteristic arc only has to satisfy the differential equation on
a tail. All geometric promises below concern the given vector field.
-/

noncomputable section
namespace Plane.AlgebraicSeries
open Euler Euler.Net LocalFlow ChooseRay Monodromy Filter Topology Set Return.Predictor
open Escape (coords)

def Characteristic (F : ℂ → ℂ) :=
  ∃ (γ : ℝ → ℂ) (v : ℂ), ‖v‖ = 1 ∧ Tendsto γ atTop (𝓝 0) ∧
    Tendsto (fun t => ‖γ t‖⁻¹ • γ t) atTop (𝓝 v) ∧
    ∀ᶠ t in atTop, γ t ≠ 0 ∧ HasDerivAt γ (F (γ t)) t

def Monodromic (F : ℂ → ℂ) :=
  Cycle.Isolated F ∧ ¬ Characteristic F ∧ ¬ Characteristic (-F)

variable {f b : Evolution ℂ} {X Y : ℂ → ℂ} {P : Program}
  {D : ℕ → Prop} {F : ℕ → ℂ → ℂ} {e : ℕ}

theorem absent (hr : f.Reverses b) (hd : f.Solves X)
    (h : ¬ Characteristic X) : NoDirection f := by
  rintro x hx ⟨hl,ht⟩ ⟨v,hv,hu⟩
  refine h ⟨f.run x,v,hv,ht,hu,?_⟩
  filter_upwards [eventually_ge_atTop 0] with t hh
  exact ⟨hr.nonzero hx hh (hl t hh),hd x t hh (hl t hh)⟩

theorem Name.analytic_unit (h : Name P e (pointField X))
    (z : ℂ) (hz : ‖z‖ < rad 0) : AnalyticAt ℝ X z := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨_,N,⟨rfl,hN⟩⟩ := hA.germ.stop
  obtain ⟨ht,hs⟩ := hA.germ.valid 0 N ⟨rfl,hN⟩
  obtain ⟨M,hM⟩ := hA.germ.box N
  have ho := (hA.germ.majorant hM ht).onBall (rad_pos _) hs
  have ha : AnalyticAt ℝ (pointField X) (coords z) := by
    apply ho.analyticAt_of_mem
    rw [Metric.mem_eball,edist_dist,dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff (rad_pos _)).mpr ((norm_coords z).trans_lt hz)
  simpa [Function.comp_def,pointField] using
    ((coords.symm.analyticAt _).comp (ha.comp (coords.analyticAt z)))

theorem names_of_system {u v : ℕ → Evolution ℂ}
    (h : ∀ i, D i → Name P i (pointField (F i)))
    (hs : Probe.System (fun i _ => D i) u F)
    (hr : ∀ i, D i → (u i).Reverses (v i))
    (hb : ∀ i, D i → (v i).Solves (-F i))
    (hm : ∀ i, D i → Monodromic (F i)) : Nonempty (Names D u v F) := by
  refine ⟨P.coeff,tails P.coeff (disk P),fun _ => 0,P.coeff_re,
    tails_re P.coeff_re (disk_re P),?_,hs,fun i hi => (h i hi).data,
    fun i hi => (h i hi).analytic_unit,fun i hi => (h i hi).lip,hr,hb,
    fun i hi => (hm i hi).1,fun i hi => ⟨absent (hr i hi) (hs.solves i hi) (hm i hi).2.1,
      absent (hr i hi).symm (hb i hi) (hm i hi).2.2⟩⟩
  exact ⟨fun p => p.2 = 0,(Primrec.eq.comp .snd (.const 0)).computablePred.to_re,
    fun _ _ _ => Iff.rfl⟩

theorem names (h : ∀ i, D i → Name P i (pointField (F i)))
    (hm : ∀ i, D i → Monodromic (F i)) :
    ∃ s : Probe.Data D F, Nonempty (Names D s.flow s.reverse F) := by
  obtain ⟨s⟩ := probe P h
  refine ⟨s,names_of_system h s.system s.reverses ?_ hm⟩
  intro e he
  rw [Probe.Data.reverse,dite_eq_left he]
  exact evolution_solves_lip (s.lip e he).neg _

theorem isolation (h : ∀ i, D i → Name P i (pointField (F i))) :
    Upper REPred D (fun i => Cycle.Isolated (F i)) := by
  obtain ⟨A,hA,ha⟩ := Isolates.isolation_exact P.coeff_re (X := fun i => pointField (F i))
    (D := D) (fun i hi => by obtain ⟨p,hp,_⟩ := (h i hi).data; exact ⟨p,hp⟩)
  refine ⟨A,hA,fun i hi => (ha i hi).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,R,hR,hh⟩
    refine ⟨R,hR,fun z hz hr he => hz (coords.injective ?_)⟩
    rw [map_zero]
    exact hh _ ((norm_coords z).trans_lt hr) (by simp [pointField,he])
  rintro ⟨R,hR,hh⟩
  exact isolated_coords (by simp [pointField,(h i hi).zero]) hR hh

end Plane.AlgebraicSeries
