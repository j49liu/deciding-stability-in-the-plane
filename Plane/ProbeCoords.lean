import Plane.ProbeFlow
import Plane.ProbeField
import Plane.Speed
import Plane.OscMaximal

/-!
# Coordinate change for maximal trajectories

The point oracle uses the maximum norm. The geometric arguments use the
Euclidean plane. A linear change of coordinates transports the time domain,
the differential equation and both reversal identities.
-/

noncomputable section
namespace Plane.Euler.Net
open Escape (coords)
open Evolution LocalFlow

@[simp] theorem coord_re (z : ℂ) : coords z 0 = z.re := rfl
@[simp] theorem coord_im (z : ℂ) : coords z 1 = z.im := rfl
@[simp] theorem coord_re' (x : Pt) : (coords.symm x).re = x 0 := rfl
@[simp] theorem coord_im' (x : Pt) : (coords.symm x).im = x 1 := rfl

theorem norm_coords (z : ℂ) : ‖coords z‖ ≤ ‖z‖ := by
  rw [norm_point]
  exact max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

theorem norm_uncoords (x : Pt) : ‖coords.symm x‖ ≤ 2*‖x‖ := by
  rw [norm_point,two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (le_max_left ..) (le_max_right ..))

def pointField (F : ℂ → ℂ) (x : Pt) : Pt := coords (F (coords.symm x))

def pointFlow (f : Evolution ℂ) : Evolution Pt where
  run x t := coords (f.run (coords.symm x) t)
  live x t := f.live (coords.symm x) t
  initial _ := f.initial _
  start x := by simp [f.start]
  origin t ht := by simpa using f.origin t ht
  fixed t ht := by simp [f.fixed t ht]
  domain := f.domain.preimage ((coords.symm.continuous.comp continuous_fst).prodMk continuous_snd)
  continuous := coords.continuous.comp_continuousOn (f.continuous.comp
    ((coords.symm.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun _ h => h))
  existence x s t hs ht := by simp only [coords.symm_apply_apply,f.existence _ _ _ hs ht]
  evolve x s t hs ht hl := by simp only [coords.symm_apply_apply,f.evolve _ _ _ hs ht hl]
  continuation x R hb := by
    refine f.continuation _ (2*R) ?_
    intro t ht hl
    have hu := norm_uncoords (coords (f.run (coords.symm x) t))
    rw [coords.symm_apply_apply] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (hb t ht hl) (by norm_num))

variable {f b : Evolution ℂ} {F : ℂ → ℂ}

@[simp] theorem pointField_coords (F : ℂ → ℂ) (x : ℂ) :
    pointField F (coords x) = coords (F x) := by simp [pointField]

@[simp] theorem pointFlow_run (f : Evolution ℂ) (x : ℂ) (t : ℝ) :
    (pointFlow f).run (coords x) t = coords (f.run x t) := by simp [pointFlow]

@[simp] theorem pointFlow_live (f : Evolution ℂ) (x : ℂ) (t : ℝ) :
    (pointFlow f).live (coords x) t ↔ f.live x t := by simp [pointFlow]

@[simp] theorem pointField_neg (F : ℂ → ℂ) : pointField (-F) = -pointField F := by
  funext x
  simp [pointField]

theorem point_reverses (hr : f.Reverses b) : (pointFlow f).Reverses (pointFlow b) := by
  constructor
  · intro x t ht hl
    obtain ⟨hu,hv⟩ := hr.forward (coords.symm x) t ht hl
    simp only [pointFlow,coords.symm_apply_apply,hu,hv,coords.apply_symm_apply,and_self]
  · intro x t ht hl
    obtain ⟨hu,hv⟩ := hr.backward (coords.symm x) t ht hl
    simp only [pointFlow,coords.symm_apply_apply,hu,hv,coords.apply_symm_apply,and_self]

theorem point_traces (hf : f.Solves F) : Traces (pointFlow f) (pointField F) := by
  intro x t ht hl
  have h := coords.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hf (coords.symm x) t ht hl)
  simpa only [pointField,pointFlow,coords.symm_apply_apply,ContinuousLinearEquiv.coe_coe,
    Function.comp_def] using h

theorem point_traces_iff : Traces (pointFlow f) (pointField F) ↔ f.Solves F := by
  refine ⟨?_,point_traces⟩
  intro h x t ht hl
  have hd := coords.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (h (coords x) t ht ((pointFlow_live f x t).mpr hl))
  simpa only [pointField,pointFlow,coords.symm_apply_apply,ContinuousLinearEquiv.coe_coe,
    Function.comp_def] using hd

theorem point_pair (hf : f.Solves F) (hb : b.Solves (-F)) (hr : f.Reverses b) :
    Traces (pointFlow f) (pointField F) ∧ Traces (pointFlow b) (-pointField F) ∧
    (pointFlow f).Reverses (pointFlow b) :=
  ⟨point_traces hf,by rw [← pointField_neg]; exact point_traces hb,point_reverses hr⟩

theorem canonical_pair (hf : LocallyLipschitz F) (hz : F 0 = 0) :
    let f := evolution_lip hf hz
    let b := evolution_lip (F := -F) hf.neg (by simp [hz])
    Traces (pointFlow f) (pointField F) ∧ Traces (pointFlow b) (-pointField F) ∧
    (pointFlow f).Reverses (pointFlow b) :=
  point_pair (evolution_solves_lip hf hz) (evolution_solves_lip hf.neg (by simp [hz]))
    (reverses_lip hf hz)

theorem point_lip (hf : LocallyLipschitz F) : LocallyLipschitz (pointField F) :=
  coords.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp
    (hf.comp coords.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz)

theorem point_zero (hz : F 0 = 0) : pointField F 0 = 0 := by simp [pointField,hz]

private theorem point_arc {x : Pt} {t : ℝ} {γ : ℝ → ℂ}
    (h : Arc F (coords.symm x) t γ) : Arc (pointField F) x t (coords ∘ γ) := by
  refine ⟨by simp [h.start],fun u hu => ?_⟩
  have hd := coords.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u (h.solve u hu)
  simpa only [pointField,coords.symm_apply_apply,ContinuousLinearEquiv.coe_coe,
    Function.comp_def] using hd

theorem point_domain (F : ℂ → ℂ) (x : Pt) (t : ℝ) :
    Live F (coords.symm x) t ↔ Live (pointField F) x t := by
  constructor
  · rintro ⟨γ,hγ⟩
    exact ⟨_,point_arc hγ⟩
  · rintro ⟨γ,hγ⟩
    refine ⟨coords.symm ∘ γ,by simp [hγ.start],fun u hu => ?_⟩
    have hd := coords.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u (hγ.solve u hu)
    simpa only [pointField,coords.symm_apply_apply,ContinuousLinearEquiv.coe_coe,
      Function.comp_def] using hd

theorem point_run (hf : LocallyLipschitz F) (x : Pt) (t : ℝ) :
    coords (LocalFlow.run F (coords.symm x) t) = LocalFlow.run (pointField F) x t := by
  by_cases hl : Live F (coords.symm x) t
  · obtain ⟨γ,hγ⟩ := hl
    rw [hγ.value hf,(point_arc hγ).value (point_lip hf)]
    rfl
  · have hn := mt (point_domain F x t).mpr hl
    simp [LocalFlow.run,hl,hn]

private theorem evolution_eq {g h : Evolution Pt} (hl : g.live = h.live) (hr : g.run = h.run) :
    g = h := by
  cases g
  cases h
  cases hl
  cases hr
  rfl

theorem point_canonical (hf : LocallyLipschitz F) (hz : F 0 = 0) :
    pointFlow (evolution_lip hf hz) = evolution_lip (point_lip hf) (point_zero hz) :=
  evolution_eq (funext fun x => funext fun t => propext (point_domain F x t))
    (funext fun x => funext fun t => point_run hf x t)

end Plane.Euler.Net
