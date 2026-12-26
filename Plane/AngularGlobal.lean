import Plane.AngularPeriodic
import Plane.CycleLimit

/-! # Finiteness and infinitude for hyperbolic angular orbits -/

namespace Plane.Angular
open Real Set Scalar Euler Euler.Net Probe Return
open Escape (coords)

def AllHyper (f : Evolution ℂ) :=
  ∀ r, 0 < r → radial f r = r → Hyperbolic (radial f) r

def Bounded (f : Evolution ℂ) :=
  ∀ z, ∃ R, ∀ t ≥ 0, f.live z t → ‖f.run z t‖ ≤ R

namespace Complete
variable {f : Evolution ℂ} (h : Complete f)
include h

omit h in
theorem no_equilibrium {z : ℂ} (hz : z ≠ 0) (F : ℂ → ℂ)
    (ha : Spiral.Angular (pointField F)) : F z ≠ 0 := by
  obtain ⟨b,_,hb⟩ := ha.radial
  have he := hb (coords z)
  rw [pointField_coords,coords.symm_apply_apply,coords.symm_apply_apply] at he
  rw [he]
  apply mul_ne_zero _ hz
  intro hh
  have hi := congrArg Complex.im hh
  simp at hi

theorem gas_iff (hs : f.LS) (hb : Bounded f) :
    f.GAS ↔ ¬ Many {C | Periodic f C} 1 := by
  constructor
  · rintro hg ⟨C,_,hc⟩
    obtain ⟨z,hz,hp,_⟩ := hc 0
    exact hg.acyclic _ hz hp
  intro hn
  obtain ⟨F,ha,hf⟩ := h.equation
  obtain ⟨b,hr⟩ := h.reverse
  have he : Continuous F := by
    have hh := coords.symm.continuous.comp (ha.lip.continuous.comp coords.continuous)
    simpa only [Function.comp_def,pointField_coords,coords.symm_apply_apply] using hh
  refine ⟨hs,fun z => ?_⟩
  obtain ⟨R,hR⟩ := hb z
  have ht : f.Trapped z R := fun t hu => ⟨h.live z t hu,hR t hu (h.live z t hu)⟩
  refine Cycle.attracted he hf hr hs ht (fun _ hz _ => no_equilibrium hz F ha) ?_
  intro x hx _ hp
  exact hn ⟨fun _ => orbit f x,fun _ _ _ => Subsingleton.elim ..,fun _ => ⟨x,hx,hp,rfl⟩⟩

theorem zero_or_two (hs : f.LAS) (hb : Bounded f) (hh : AllHyper f) :
    f.GAS ∨ Many {C | Periodic f C} 2 := by
  by_cases hg : f.GAS
  · exact .inl hg
  have hm := (h.count 1).mp (not_not.mp (mt (h.gas_iff hs.1 hb).mpr hg))
  obtain ⟨r,_,hr⟩ := hm
  obtain ⟨hr₀,hfix⟩ := hr 0
  obtain ⟨F,ha,hf⟩ := h.equation
  obtain ⟨b,hrev⟩ := h.reverse
  obtain ⟨a,⟨s⟩⟩ := Spiral.section_exists ha (point_traces hf) (point_reverses hrev)
  have ht := s.las_iff.mp ((Angular.las_iff f).mp hs)
  have hbd (x : ℝ) (hx : 0 < x) : BddAbove (range (fun n : ℕ => (radial f)^[n] x)) := by
    obtain ⟨M,hM⟩ := hb x
    refine ⟨M,?_⟩
    rintro _ ⟨n,rfl⟩
    have hn := hM (n*(2*π)) (by positivity) (h.live _ _ (by positivity))
    rw [h.iterate hx,Complex.norm_real,Real.norm_of_nonneg
      (le_of_lt (h.global.positive.iterate n hx))] at hn
    exact hn
  obtain ⟨y,z,hy,hyz,h₁,h₂⟩ := h.global.two_fixed_points ht hbd hr₀ hfix (hh _ hr₀ hfix)
  right
  apply (h.count 2).mpr
  refine ⟨![y,z],?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hyz.ne,hyz.ne']
  · intro i
    fin_cases i
    · exact ⟨hy,h₁⟩
    exact ⟨hy.trans hyz,h₂⟩

end Complete

variable {D : ℕ → Prop} {f : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}

theorem count_enumerable (s : System (fun e _ => D e) f F)
    (ha : ∀ e, D e → Spiral.Angular (pointField (F e)))
    (hc : ∀ e, D e → Complete (f e)) (hh : ∀ e, D e → AllHyper (f e)) :
    ∃ A, Enumerable A ∧ ∀ e, D e → ∀ k, A e k ↔ Many {C | Periodic (f e) C} k := by
  obtain ⟨L,hl,hl'⟩ := signs s ha false
  obtain ⟨R,hr,hr'⟩ := signs s ha true
  refine ⟨_,atLeast_re hl hr,fun e he k => ?_⟩
  have h := hc e he
  rw [h.count k]
  apply atLeast_iff h.global (hh e he)
  · intro q
    rw [hl' e he q]
    simp only [Sign,h.live_pt _ _ two_pi_pos.le,Bool.false_eq_true,ite_false,true_and]
  · intro q
    rw [hr' e he q]
    simp only [Sign,h.live_pt _ _ two_pi_pos.le,ite_true,true_and]

theorem count_upper (s : System (fun e _ => D e) f F)
    (ha : ∀ e, D e → Spiral.Angular (pointField (F e)))
    (hc : ∀ e, D e → Complete (f e)) (hh : ∀ e, D e → AllHyper (f e)) :
    Upper PiTwo D (fun e => {C | Periodic (f e) C}.Infinite) ∧
      Upper SigmaTwo D (fun e => {C | Periodic (f e) C}.Finite) := by
  obtain ⟨A,hA,h⟩ := count_enumerable s ha hc hh
  refine ⟨⟨_,Index.pi_all hA,fun e he => ?_⟩,
    ⟨fun e => ¬ ∀ k, A e k,Index.pi_all hA,fun e he => ?_⟩⟩
  · simp only [h e he,infinite_iff]
  · simp only [h e he,← infinite_iff,not_infinite]

end Plane.Angular
