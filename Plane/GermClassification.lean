import Plane.AlgebraicMonodromy
import Plane.AlgebraicSeriesLocal
import Plane.SlitDualNames

/-! # Local stability from a single Taylor disk

The name gives a graph of exact coefficients and at least one absolute
tail certificate. The field can be arbitrary outside the named germ.
-/
noncomputable section
namespace Plane.AlgebraicSeries
open Euler.Net ChooseRay LocalFlow Filter Topology Return.Predictor

variable {F X : ℂ → ℂ} {r : ℝ}

theorem Characteristic.transfer (h : Characteristic X)
    (hr : 0 < r) (he : ∀ z, ‖z‖ < r → X z = F z) : Characteristic F := by
  obtain ⟨γ,v,hv,ht,hd,hh⟩ := h
  refine ⟨γ,v,hv,ht,hd,?_⟩
  filter_upwards [hh,ht.eventually (Metric.ball_mem_nhds 0 hr)] with t hu hz
  rw [← he _ (by simpa using hz)]
  exact hu

theorem Monodromic.transfer (h : Monodromic F) (hr : 0 < r)
    (he : ∀ z, ‖z‖ < r → X z = F z) : Monodromic X := by
  obtain ⟨⟨R,hR,hi⟩,ha,hb⟩ := h
  refine ⟨⟨min r R,lt_min hr hR,fun z hz hu => ?_⟩,fun hx => ha (hx.transfer hr he),
    fun hx => hb (hx.transfer hr fun z hz => congrArg Neg.neg (he z hz))⟩
  rw [he _ (lt_min_iff.mp hu).1]
  exact hi z hz (lt_min_iff.mp hu).2

/-- The local nonaccumulation statement applies only to entire cycles
contained in a sufficiently small neighborhood of the singularity. -/
def Nonaccumulation : Prop :=
  ∀ {X : ℂ → ℂ} (hl : LocallyLipschitz X) (hz : X 0 = 0),
    AnalyticAt ℝ X 0 → Monodromic X → NoSmallIsolated (evolution_lip hl hz)

variable {g : Isolates.Graph} {u : Disk} {D : ℕ → Prop} {V : ℕ → ℂ → ℂ}

theorem local_names (hg : Isolates.Enumerable g) (hu : Disk.Enumerable u)
    (h : ∀ i, D i → ∃ A, Germ g u i A (pointField (V i)))
    (hm : ∀ i, D i → Monodromic (V i)) :
    ∃ (X : ℕ → ℂ → ℂ) (s : Probe.Data D X), Nonempty (Names D s.flow s.reverse X) ∧
      ∀ i, D i → Monodromic (X i) ∧ ∃ r > (0:ℝ), ∀ z, ‖z‖ < r → X i z = V i z := by
  obtain ⟨X,k,R,q,s,hR,hq,hx⟩ := local_bridge hg hu h
  have he i hi z hz := ((hx i hi).2.1 z hz).1
  have hX i hi := (hm i hi).transfer (rad_pos _) (he i hi)
  have hb (i : ℕ) (hi : D i) : (s.reverse i).Solves (-X i) := by
    rw [Probe.Data.reverse,dite_eq_left hi]
    exact evolution_solves_lip (s.lip i hi).neg _
  refine ⟨X,s,?_,fun i hi => ⟨hX i hi,_,rad_pos _,he i hi⟩⟩
  exact ⟨g,q,k,hg,hq,⟨R,hR,fun i hi => (hx i hi).1⟩,s.system,fun i hi => (hx i hi).2.2,
    fun i hi z hz => ((hx i hi).2.1 z hz).2,s.lip,s.reverses,hb,fun i hi => (hX i hi).1,
    fun i hi => ⟨absent (s.reverses i hi) (s.system.solves i hi) (hX i hi).2.1,
      absent (s.reverses i hi).symm (hb i hi) (hX i hi).2.2⟩⟩

theorem local_dual (hg : Isolates.Enumerable g) (hu : Disk.Enumerable u)
    (h : ∀ i, D i → ∃ A, Germ g u i A (pointField (V i)))
    (hm : ∀ i, D i → Monodromic (V i)) (i : ℕ) (hi : D i) :
    (ODE.LS (V i) ↔ ¬ ODE.LAS (-V i)) ∧ (ODE.LAS (V i) ↔ ¬ ODE.LS (-V i)) := by
  obtain ⟨X,s,⟨N⟩,hx⟩ := local_names hg hu h hm
  obtain ⟨_,r,hr,he⟩ := hx i hi
  have hf := stability (s.lip i hi) hr he
  have hb := stability (Y := -V i) (s.lip i hi).neg hr (fun z hz => congrArg Neg.neg (he z hz))
  have hv : ODE.Realizes (s.reverse i) (-X i) := by
    rw [Probe.Data.reverse,dite_eq_left hi]
    exact realizes_lip (s.lip i hi).neg _
  rw [← hf.1,← hf.2,← hb.1,← hb.2,← (s.realizes i hi).ls,← (s.realizes i hi).las,
    ← hv.ls,← hv.las]
  exact N.dual i hi

theorem local_predictions (hg : Isolates.Enumerable g) (hu : Disk.Enumerable u)
    (h : ∀ i, D i → ∃ A, Germ g u i A (pointField (V i)))
    (hm : ∀ i, D i → Monodromic (V i)) (hn : Nonaccumulation) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ i, D i →
      ∀ᶠ n in atTop, Correct (ODE.LS (V i)) (ODE.LAS (V i)) (G i n) := by
  obtain ⟨X,s,⟨N⟩,hx⟩ := local_names hg hu h hm
  have hf (i : ℕ) (hi : D i) : NoSmallIsolated (s.flow i) := by
    rw [s.eq i hi]
    exact hn _ _ (N.analytic i hi 0 (by rw [norm_zero]; exact rad_pos _)) (hx i hi).1
  obtain ⟨G,hG,hh⟩ := N.predictions hf
  refine ⟨G,hG,fun i hi => ?_⟩
  obtain ⟨_,r,hr,he⟩ := hx i hi
  obtain ⟨hl,ha⟩ := stability (s.lip i hi) hr he
  simpa only [Correct,(s.realizes i hi).ls,(s.realizes i hi).las,hl,ha] using hh i hi

def Center (X : ℂ → ℂ) :=
  ODE.LS X ∧ ∃ δ > (0:ℝ), ∀ x : ℂ, 0 < ‖x‖ → ‖x‖ < δ →
    ∃ γ, ODE.Solves X x γ ∧ ∃ T > (0:ℝ), γ T = x

private theorem center_move (hl : ODE.LS F) (hr : 0 < r)
    (he : ∀ z, ‖z‖ < r → X z = F z) (h : Center X) : Center F := by
  obtain ⟨hs,δ,hδ,hp⟩ := h
  obtain ⟨d,hd,hb⟩ := hs r hr
  refine ⟨hl,min δ d,lt_min hδ hd,fun x hx hu => ?_⟩
  obtain ⟨γ,hγ,hT⟩ := hp x hx (lt_min_iff.mp hu).1
  refine ⟨γ,⟨hγ.1,fun t ht => ?_⟩,hT⟩
  change HasDerivWithinAt γ (F (γ t)) (Set.Ici 0) t
  rw [← he _ ((hb x (lt_min_iff.mp hu).2).2 γ hγ t ht)]
  exact hγ.2 t ht

theorem center_eq (hl : LocallyLipschitz X) (hr : 0 < r)
    (he : ∀ z, ‖z‖ < r → X z = F z) : Center X ↔ Center F := by
  have h := (stability hl hr he).1
  exact ⟨fun hc => center_move (h.mp hc.1) hr he hc,
    fun hc => center_move (h.mpr hc.1) hr (fun z hz => (he z hz).symm) hc⟩

theorem center_realizes {f : Evolution ℂ} (h : ODE.Realizes f X) :
    f.LS ∧ Return.Rotation.Center f ↔ Center X := by
  constructor
  · rintro ⟨hl,δ,hδ,hc⟩
    obtain ⟨d,hd,hs⟩ := hl 1 one_pos
    refine ⟨h.ls.mp hl,min δ d,lt_min hδ hd,fun x hx hu => ?_⟩
    obtain ⟨t,ht,_,he⟩ := hc x hx (lt_min_iff.mp hu).1
    exact ⟨_,h.solve x (fun u h => (hs x (lt_min_iff.mp hu).2 u h).1),t,ht,he⟩
  rintro ⟨hl,δ,hδ,hc⟩
  refine ⟨h.ls.mpr hl,δ,hδ,fun x hx hu => ?_⟩
  obtain ⟨γ,hγ,T,hT,he⟩ := hc x hx hu
  obtain ⟨h₁,h₂⟩ := h.maximal x γ hγ T hT.le
  exact ⟨T,hT,h₁,h₂.trans he⟩

theorem local_center (hg : Isolates.Enumerable g) (hu : Disk.Enumerable u)
    (h : ∀ i, D i → ∃ A, Germ g u i A (pointField (V i)))
    (hm : ∀ i, D i → Monodromic (V i)) :
    ∃ A, REPred A ∧ ∀ i, D i → (A i ↔ ¬ Center (V i)) := by
  obtain ⟨X,s,⟨N⟩,hx⟩ := local_names hg hu h hm
  obtain ⟨A,hA,hh⟩ := N.center
  refine ⟨A,hA,fun i hi => ?_⟩
  obtain ⟨_,r,hr,he⟩ := hx i hi
  rw [hh i hi,center_realizes (s.realizes i hi),center_eq (s.lip i hi) hr he]

end Plane.AlgebraicSeries
