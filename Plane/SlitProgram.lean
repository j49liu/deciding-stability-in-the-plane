import Plane.SlitAxis
import Plane.SlitInterval
import Plane.ChooseRaySelection
import Plane.ChooseRaySystem

/-! # A return interval from local Taylor data and a field oracle -/
noncomputable section
namespace Plane.ChooseRay
open Filter Set Topology Euler Euler.Net Probe Scalar Numeric Monodromy
open Focal.Exact (algebraicNames)

structure Names (D : ℕ → Prop) (f b : ℕ → Evolution ℂ) (F : ℕ → ℂ → ℂ) where
  g : Isolates.Graph
  q : Tails
  k : ℕ → ℕ
  coeff : Isolates.Enumerable g
  tails : Tails.Enumerable q
  radius : ∃ R : ℕ × ℕ → Prop, REPred R ∧ ∀ e, D e → ∀ j, R (e,j) ↔ j = k e
  oracle : System (fun i _ => D i) f F
  expansion : ∀ i, D i → ∃ p, Isolates.Program algebraicNames.val g i (pointField (F i)) p ∧
    Tails.Bounds q i (pointField (F i)) p
  analytic : ∀ i, D i → ∀ z, ‖z‖ < rad (k i) → AnalyticAt ℝ (F i) z
  lip : ∀ i, D i → LocallyLipschitz (F i)
  reverse : ∀ i, D i → (f i).Reverses (b i)
  backward : ∀ i, D i → (b i).Solves (-F i)
  isolated : ∀ i, D i → ∃ R > (0:ℝ), ∀ z, z ≠ 0 → ‖z‖ < R → F i z ≠ 0
  absent : ∀ i, D i → NoDirection (f i) ∧ NoDirection (b i)

variable {D : ℕ → Prop} {f b : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}

theorem Names.zero (h : Names D f b F) (i : ℕ) (hi : D i) : F i 0 = 0 := by
  obtain ⟨_,hp,_⟩ := h.expansion i hi
  have hz := hp.zero
  simpa [pointField] using hz

theorem Names.disks (h : Names D f b F) :
    ∃ (n : ℕ → ℕ) (s : ℕ → Bool),
      Slit.Disks D (fun i => turn (s i) (f i)) (fun i => turn (s i) (b i))
        (fun i => field (s i) (F i)) (fun i => -field (s i) (F i)) (fun _ => 1)
        (fun i => rad (n i)) ∧ (∀ i, D i → h.k i ≤ n i) := by
  obtain ⟨A,hA,hsel⟩ := selection h.coeff h.tails
  obtain ⟨R,hR,hk'⟩ := h.radius
  let B (e n : ℕ) (s : Bool) := (∃ j, R (e,j) ∧ j ≤ n) ∧ A e n s
  have hB : REPred (fun z : ℕ × ℕ × Bool => B z.1 z.2.1 z.2.2) := by
    refine both (enum_exists ?_) hA
    exact both (pre hR ((Primrec.fst.comp .fst).pair .snd))
      (Primrec.nat_le.comp .snd (Primrec.fst.comp (Primrec.snd.comp .fst))).computablePred.to_re
  have good (e : ℕ) (he : D e) :
      (∀ n s, B e n s → Chosen (f e) (b e) (F e) n s) ∧ ∃ s, ∀ᶠ n in atTop, B e n s := by
    obtain ⟨p,hp,ht⟩ := h.expansion e he
    have ha := h.analytic e he 0 (by rw [norm_zero]; exact rad_pos _)
    obtain ⟨hc,s,hs⟩ := hsel hp ht (h.reverse e he) (h.oracle.solves e he)
      (h.backward e he) (h.lip e he).continuous ha (h.isolated e he) (h.absent e he).1
      (h.absent e he).2
    refine ⟨fun n s h => hc n s h.2,s,?_⟩
    filter_upwards [eventually_ge_atTop (h.k e),hs] with n hn ha
    exact ⟨⟨h.k e,(hk' e he _).mpr rfl,hn⟩,ha⟩
  obtain ⟨n,s,hk,hc,hb,ht⟩ := choose_disk (A := B) hB good
  refine ⟨n,s,⟨system ht h.oracle,?_,hk,fun _ _ => rad_pos _,
    fun i hi => (hc i hi).forward',fun i hi => (hc i hi).backward',
    fun i hi => (hc i hi).positive⟩,?_⟩
  · exact ⟨Known.one,Known.zero⟩
  · intro i hi
    obtain ⟨j,hj,hjn⟩ := (hb i hi).1
    rwa [← (hk' i hi j).mp hj]

theorem Names.interval (h : Names D f b F) :
    ∃ (s : ℕ → Bool) (a : ℕ → ℝ) (P : ℕ → ℝ → ℝ)
      (S : Slit.Input D (fun i => turn (s i) (f i)) (fun i => field (s i) (F i))
        (fun _ => 1) a P),
      Slit.RegularArcs S ∧ (∀ i (hi : D i), AnalyticOnNhd ℝ (S.rays i hi).time (Ioo 0 (a i))) ∧
      ∀ i, D i → AnalyticOnNhd ℝ (P i) (Ioo 0 (a i)) := by
  obtain ⟨n,s,d,hn⟩ := h.disks
  refine ⟨s,d.interval ?_ ?_ ?_⟩
  · intro i hi
    have hl := (mirror (s i)).isometry.lipschitzWith.locallyLipschitz
    exact hl.comp ((h.lip i hi).comp hl)
  · intro i hi
    simp [field,h.zero i hi]
  intro i hi z hz
  exact field_analyticAt _ (h.analytic i hi _ (by simpa using hz.trans_le (rad_anti (hn i hi))))

end Plane.ChooseRay
