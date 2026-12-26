import Plane.AlgebraicSeriesGuessSearch
import Plane.GermClassification

/-!
# Stability predictions from exact Taylor coefficients alone

The expanded input pairs a field index with a candidate geometric
bound. It supplies an ordinary disk program. While a candidate is in
use the prediction procedure is evaluated at the current stage. Once
the bound stops changing, the same stage counter tends to infinity on
that valid input.
-/
noncomputable section
namespace Plane.AlgebraicSeries.Guess
open Euler Euler.Net ChooseRay Filter Topology Return.Predictor
open Escape (coords)

def lift (g : Isolates.Graph) : Isolates.Graph := fun i => g i.unpair.1
def disk : Disk := fun i d N => d = scale i.unpair.2 ∧ N = 1

theorem lift_re {g : Isolates.Graph} (hg : Isolates.Enumerable g) :
    Isolates.Enumerable (lift g) := by
  unfold Isolates.Enumerable at hg
  have h := Primrec.fst.comp (Primrec.unpair.comp
    (Primrec.fst (α := ℕ) (β := ℕ × ℕ × Isolates.Coeff)))
  have hr := Euler.pre hg (h.pair (Primrec.snd (α := ℕ) (β := ℕ × ℕ × Isolates.Coeff)))
  exact hr

theorem scale_pr : Primrec scale :=
  Primrec.nat_sub.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 8) .succ) .succ) (.const 1)

theorem disk_re : Disk.Enumerable disk := by
  have h := scale_pr.comp (Primrec.snd.comp (Primrec.unpair.comp
    (Primrec.fst (α := ℕ) (β := ℕ × ℕ))))
  exact both (Primrec.eq.comp (Primrec.fst.comp .snd) h).computablePred.to_re
    (Primrec.eq.comp (Primrec.snd.comp .snd) (.const 1)).computablePred.to_re

def summed (A : Index → Pt) (z : ℂ) := coords.symm (∑' j, term A (coords z) j)

lemma point_summed (A : Index → Pt) (z : Pt) :
    pointField (summed A) z = ∑' j, term A z j := by simp [pointField,summed]

variable {g : Isolates.Graph} {D : ℕ → Prop} {F : ℕ → ℂ → ℂ}
    {A : Index → Pt} {Y : ℂ → ℂ} {e : ℕ}

theorem Untailed.agrees (h : Untailed g e A (pointField Y)) : summed A =ᶠ[𝓝 0] Y := by
  have ht : Tendsto coords (𝓝 (0:ℂ)) (𝓝 0) := by
    simpa using coords.continuous.tendsto 0
  filter_upwards [ht.eventually h.represents] with z hz
  simp only [summed,hz.tsum_eq,pointField_coords,coords.symm_apply_apply]

theorem Untailed.germ {i : ℕ} (h : Untailed g i.unpair.1 A (pointField Y))
    (hb : Good A i.unpair.2) : Germ (lift g) disk i A (pointField (summed A)) := by
  refine ⟨⟨h.get,h.exactCoeff⟩,?_,⟨_,_,rfl,rfl⟩,?_⟩
  · simpa [pointField,h.agrees.self_of_nhds] using h.zero
  · rintro _ _ ⟨rfl,rfl⟩
    refine ⟨hb.tail,fun z hz => ?_⟩
    rw [point_summed]
    exact (hb.summable h.toCoefficients hz).hasSum

theorem reduce (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (F e))) :
    ∃ (g' : Isolates.Graph) (u' : Disk) (D' : ℕ → Prop) (X : ℕ → ℂ → ℂ),
      Isolates.Enumerable g' ∧ Disk.Enumerable u' ∧
      (∀ i, D' i → D i.unpair.1 ∧ (X i =ᶠ[𝓝 0] F i.unpair.1) ∧
        ∃ A, Germ g' u' i A (pointField (X i))) ∧
      ∃ S : ℕ → ℕ → ℕ, Primrec₂ S ∧
        ∀ e, D e → ∃ i, D' i ∧ i.unpair.1 = e ∧ ∀ᶠ t in atTop, S e t = i := by
  choose! a ha using h
  let D' (i : ℕ) := D i.unpair.1 ∧ Good (a i.unpair.1) i.unpair.2
  let X (i : ℕ) := summed (a i.unpair.1)
  obtain ⟨q,hq,hs⟩ := search hg
  refine ⟨lift g,disk,D',X,lift_re hg,disk_re,?_,fun e t => Nat.pair e (q e t),
    Primrec₂.natPair.comp₂ Primrec₂.left hq,?_⟩
  · intro i hi
    have hp := ha _ hi.1
    exact ⟨hi.1,hp.agrees,_,hp.germ hi.2⟩
  · intro e he
    obtain ⟨n,hn,ht⟩ := hs (ha e he)
    refine ⟨Nat.pair e n,by simp [D',he,hn],by simp,?_⟩
    filter_upwards [ht] with t ht
    rw [ht]

/-- A total stage procedure composed with a stabilizing choice of input
still uses one stage parameter. -/
theorem compose {D' : ℕ → Prop} {S : ℕ → ℕ → ℕ} (hS : Primrec₂ S)
    (hs : ∀ e, D e → ∃ i, D' i ∧ i.unpair.1 = e ∧ ∀ᶠ t in atTop, S e t = i)
    {P : ℕ → Bool × Bool → Prop} {G : ℕ → ℕ → Bool × Bool} (hG : Primrec₂ G)
    (hp : ∀ i, D' i → ∀ᶠ t in atTop, P i.unpair.1 (G i t)) :
    ∃ H : ℕ → ℕ → Bool × Bool, Primrec₂ H ∧
      ∀ e, D e → ∀ᶠ t in atTop, P e (H e t) := by
  refine ⟨fun e t => G (S e t) t,hG.comp₂ hS Primrec₂.right,fun e he => ?_⟩
  obtain ⟨i,hi,rfl,ht⟩ := hs e he
  filter_upwards [ht,hp i hi] with t ht hh
  rw [ht]
  exact hh

theorem predictions_for (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (F e)))
    (hm : ∀ e, D e → Monodromic (F e))
    (hn : ∀ e, D e → ∀ (V : ℂ → ℂ) (hl : LocallyLipschitz V) (hz : V 0 = 0),
      AnalyticAt ℝ V 0 → Monodromic V → V =ᶠ[𝓝 0] F e →
      NoSmallIsolated (LocalFlow.evolution_lip hl hz)) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
      ∀ᶠ n in atTop, Correct (ODE.LS (F e)) (ODE.LAS (F e)) (G e n) := by
  obtain ⟨g',u',D',X,hg',hu',hv,S,hS,hs⟩ := reduce hg h
  have he (i : ℕ) (hi : D' i) :
      ∃ r > (0:ℝ), ∀ z, ‖z‖ < r → X i z = F i.unpair.1 z := by
    obtain ⟨r,hr,hx⟩ := Metric.eventually_nhds_iff.mp (hv i hi).2.1
    exact ⟨r,hr,fun z hz => hx (by simpa using hz)⟩
  have hm' (i : ℕ) (hi : D' i) : Monodromic (X i) := by
    obtain ⟨r,hr,hx⟩ := he i hi
    exact (hm _ (hv i hi).1).transfer hr hx
  obtain ⟨V,s,⟨N⟩,hV⟩ := local_names hg' hu' (fun i hi => (hv i hi).2.2) hm'
  have hf (i : ℕ) (hi : D' i) : NoSmallIsolated (s.flow i) := by
    rw [s.eq i hi]
    refine hn _ (hv i hi).1 _ _ _ (N.analytic i hi 0 (by rw [norm_zero]; exact rad_pos _))
      (hV i hi).1 (Filter.EventuallyEq.trans ?_ (hv i hi).2.1)
    obtain ⟨_,r,hr,he⟩ := hV i hi
    exact Metric.eventually_nhds_iff.mpr ⟨r,hr,fun z hz => he z (by simpa using hz)⟩
  obtain ⟨G,hG,hp⟩ := N.predictions hf
  refine compose hS hs (P := fun e => Correct (ODE.LS (F e)) (ODE.LAS (F e))) hG ?_
  intro i hi
  obtain ⟨r,hr,hx⟩ := he i hi
  obtain ⟨_,b,hb,hb'⟩ := hV i hi
  have hvf (z : ℂ) (hz : ‖z‖ < min b r) : V i z = F i.unpair.1 z :=
    (hb' z (lt_min_iff.mp hz).1).trans (hx z (lt_min_iff.mp hz).2)
  obtain ⟨hl,ha⟩ := stability (s.lip i hi) (lt_min hb hr) hvf
  simpa only [Correct,(s.realizes i hi).ls,(s.realizes i hi).las,hl,ha] using hp i hi

theorem predictions (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (F e)))
    (hm : ∀ e, D e → Monodromic (F e)) (hn : Nonaccumulation) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
      ∀ᶠ n in atTop, Correct (ODE.LS (F e)) (ODE.LAS (F e)) (G e n) :=
  predictions_for hg h hm (fun _ _ _ hl hz ha hm _ => hn hl hz ha hm)

end Plane.AlgebraicSeries.Guess
