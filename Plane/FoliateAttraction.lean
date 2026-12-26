import Plane.LocalAttraction
import Plane.AlgebraicCharacteristic
import Plane.Search

/-!
# Stability decisions under a promise of attraction

Attraction from a neighborhood excludes other equilibria there.
For an analytic germ it also forces any instability to admit an
outgoing characteristic trajectory. The promise provides no radius
and no rate of convergence.
-/

namespace Plane.Foliate
open AlgebraicSeries LocalFlow Filter Set Topology Euler.Net

def Attraction (F : ℂ → ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x, ‖x‖ < δ → ODE.Basin F x

def GlobalAttraction (F : ℂ → ℂ) : Prop := ∀ x, ODE.Basin F x

variable {F : ℂ → ℂ}

theorem GlobalAttraction.local_attraction (h : GlobalAttraction F) : Attraction F :=
  ⟨1,one_pos,fun x _ => h x⟩

theorem Attraction.isolated (h : Attraction F) (hl : LocallyLipschitz F) :
    Cycle.Isolated F := by
  obtain ⟨δ,hδ,ht⟩ := h
  refine ⟨δ,hδ,?_⟩
  intro x hx hd hz
  obtain ⟨γ,hγ,ht'⟩ := ht x hd
  have hconst : ODE.Solves F x (fun _ => x) :=
    ⟨rfl,fun t _ => by simpa [hz] using hasDerivWithinAt_const t (Ici 0) x⟩
  have hu : Tendsto (fun _ : ℝ => x) atTop (𝓝 0) :=
    ht'.congr' ((eventually_ge_atTop _).mono fun _ h => hγ.unique hconst hl h)
  exact hx (tendsto_nhds_unique tendsto_const_nhds hu)

theorem attraction_iff (hl : LocallyLipschitz F) (hz : F 0 = 0) :
    Attraction F ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ x, ‖x‖ < δ → (evolution_lip hl hz).Attracted x := by
  simp only [Attraction,(realizes_lip hl hz).basin]

theorem Attraction.ls (h : Attraction F) (hl : LocallyLipschitz F) (hz : F 0 = 0)
    (ha : AnalyticAt ℝ F 0) : ODE.LS F ↔ ¬ Characteristic (-F) := by
  constructor
  · exact fun hs ho => outgoing hl hz ho hs
  · intro hn
    apply (Transverse.local_attraction hl hz ha ((attraction_iff hl hz).mp h)).1.mpr
    exact absent (reverses_lip hl hz).symm (evolution_solves_lip hl.neg _) hn

theorem Attraction.las (h : Attraction F) (hl : LocallyLipschitz F) (hz : F 0 = 0)
    (ha : AnalyticAt ℝ F 0) : ODE.LAS F ↔ ¬ Characteristic (-F) :=
  (show ODE.LAS F ↔ ODE.LS F from ⟨And.left,fun hs => ⟨hs,h⟩⟩).trans (h.ls hl hz ha)

theorem GlobalAttraction.gas (h : GlobalAttraction F) (hl : LocallyLipschitz F)
    (hz : F 0 = 0) (ha : AnalyticAt ℝ F 0) : ODE.GAS F ↔ ¬ Characteristic (-F) :=
  (show ODE.GAS F ↔ ODE.LS F from ⟨And.left,fun hs => ⟨hs,h⟩⟩).trans
    (h.local_attraction.ls hl hz ha)

variable {D : ℕ → Prop} {V : ℕ → ℂ → ℂ}

theorem complement_on {P Q : ℕ → Prop} (h : Search.DecidesOn D P)
    (he : ∀ i, D i → (Q i ↔ ¬ P i)) : Search.DecidesOn D Q := by
  obtain ⟨k,hk,hk'⟩ := h
  have hv : Computable₂ (fun _ x : ℕ => 1 - x) :=
    (Primrec.nat_sub.comp (.const 1) .snd).to_comp
  refine ⟨_,hk.map hv,?_⟩
  intro i hi
  refine (Part.mem_map_iff _).mpr ⟨_,hk' i hi,?_⟩
  by_cases hp : P i <;> simp [Rates.bit,he i hi,hp]

theorem attraction_decisions (hl : ∀ i, D i → LocallyLipschitz (V i))
    (hz : ∀ i, D i → V i 0 = 0) (ha : ∀ i, D i → AnalyticAt ℝ (V i) 0)
    (ht : ∀ i, D i → Attraction (V i))
    (h : Search.DecidesOn D (fun i => Characteristic (-V i))) :
    Search.DecidesOn D (fun i => ODE.LS (V i)) ∧
    Search.DecidesOn D (fun i => ODE.LAS (V i)) :=
  ⟨complement_on h (fun i hi => (ht i hi).ls (hl i hi) (hz i hi) (ha i hi)),
   complement_on h (fun i hi => (ht i hi).las (hl i hi) (hz i hi) (ha i hi))⟩

theorem global_decisions (hl : ∀ i, D i → LocallyLipschitz (V i))
    (hz : ∀ i, D i → V i 0 = 0) (ha : ∀ i, D i → AnalyticAt ℝ (V i) 0)
    (ht : ∀ i, D i → GlobalAttraction (V i))
    (h : Search.DecidesOn D (fun i => Characteristic (-V i))) :
    Search.DecidesOn D (fun i => ODE.LS (V i)) ∧
    Search.DecidesOn D (fun i => ODE.LAS (V i)) ∧
    Search.DecidesOn D (fun i => ODE.GAS (V i)) := by
  obtain ⟨hs,ha'⟩ := attraction_decisions hl hz ha (fun i hi => (ht i hi).local_attraction) h
  exact ⟨hs,ha',complement_on h (fun i hi => (ht i hi).gas (hl i hi) (hz i hi) (ha i hi))⟩

theorem attraction_names {P : Program} (hn : ∀ i, D i → Name P i (pointField (V i)))
    (ht : ∀ i, D i → Attraction (V i))
    (h : Search.DecidesOn D (fun i => Characteristic (-V i))) :
    Search.DecidesOn D (fun i => ODE.LS (V i)) ∧
    Search.DecidesOn D (fun i => ODE.LAS (V i)) :=
  attraction_decisions (fun i hi => (hn i hi).lip) (fun i hi => (hn i hi).zero)
    (fun i hi => (hn i hi).analytic) ht h

theorem global_names {P : Program} (hn : ∀ i, D i → Name P i (pointField (V i)))
    (ht : ∀ i, D i → GlobalAttraction (V i))
    (h : Search.DecidesOn D (fun i => Characteristic (-V i))) :
    Search.DecidesOn D (fun i => ODE.LS (V i)) ∧
    Search.DecidesOn D (fun i => ODE.LAS (V i)) ∧
    Search.DecidesOn D (fun i => ODE.GAS (V i)) :=
  global_decisions (fun i hi => (hn i hi).lip) (fun i hi => (hn i hi).zero)
    (fun i hi => (hn i hi).analytic) ht h

end Plane.Foliate
