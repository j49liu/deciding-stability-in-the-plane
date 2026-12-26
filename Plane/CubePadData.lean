import Plane.CubeConjugacy
import Plane.CubePadMixed
import Plane.CubePadGrid

/-! # From cylindrical mixed derivative data to full rational grids -/
noncomputable section
namespace Plane.Euler.Cube
open Pad (Axis Extra component)
open Net (Pt)
open scoped ContDiff
variable {n : ℕ}

def request (q : Data.Query (2+n)) : Pad.Request n :=
  (q.1,q.2.1,q.2.2.1.map (label n),q.2.2.2)

theorem request_pr (n : ℕ) : Primrec (request (n := n)) := by
  have hw : Primrec (fun q : Data.Query (2+n) => q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  exact Primrec.fst.pair ((Primrec.fst.comp .snd).pair
    ((Primrec.list_map hw ((Primrec.dom_finite (label n)).comp .snd).to₂).pair
      (Primrec.snd.comp (Primrec.snd.comp .snd))))

theorem blocks_uniform {f : ℕ → Pt × Extra n → ℝ} {i : Axis n}
    (hs : ∀ e, ContDiff ℝ ∞ (f e)) (h : Pad.Uniform i f) :
    Data.Uniform (fun e => f e ∘ blocks n) := by
  obtain ⟨M,T,hm,ht,hT⟩ := h
  have hM := hm.comp (request_pr n)
  have hR : Primrec (fun q : Data.Query (2+n) => q.2.1) := Primrec.fst.comp .snd
  have hC := (expand_pr i).to_comp.comp (hR.to_comp.pair
    (hM.to_comp.pair (ht.comp (request_pr n).to_comp)))
  refine ⟨_,_,hM,hC,fun e r w d hd => ?_⟩
  rw [mixed_blocks (hs e)]
  exact expand_table (hT e r _ d hd)

theorem component_contDiff {F : Pt × Extra n → Pt × Extra n} (hs : ContDiff ℝ ∞ F)
    (i : Axis n) : ContDiff ℝ ∞ (fun x => component i (F x)) := by
  cases i with
  | inl k => exact contDiff_pi.mp hs.fst k
  | inr k => exact contDiff_pi.mp hs.snd k

theorem transport_uniform {F : ℕ → Pt × Extra n → Pt × Extra n}
    (hs : ∀ e, ContDiff ℝ ∞ (F e)) (h : Pad.SmoothName F) (i : Fin (2+n)) :
    Data.Uniform (fun e z => transport (F e) z i) := by
  simp only [transport,Function.comp_apply,component_blocks_symm]
  exact blocks_uniform (fun e => component_contDiff (hs e) (label n i)) (h (label n i))

theorem regular_uniform {F : ℕ → ℂ × Extra n → ℂ × Extra n} (h : Pad.Regular F)
    (i : Fin (2+n)) : Data.Uniform (fun e z => transport (Pad.cartesian (F e)) z i) :=
  transport_uniform (fun e => cartesian_smooth (h.smooth e)) h.data i

end Plane.Euler.Cube
