import Plane.LoopRays
import Plane.FlowDirections
import Plane.FlowDerivative

/-!
# Splicing the two halves of a homoclinic orbit

Positive time follows the backward evolution. At every finite
time the splice agrees locally with a translate of a backward orbit,
including at the splice point. Hence the same derivative formula
holds everywhere.
-/
noncomputable section
namespace Plane.Transverse
open Plane.Evolution Filter Set Topology

variable {f b : Evolution ℂ} {x : ℂ}

def splice (f b : Evolution ℂ) (x : ℂ) (t : ℝ) :=
  if 0 ≤ t then b.run x t else f.run x (-t)

theorem splice_top (f : Evolution ℂ) (hb : b.Attracted x) :
    Tendsto (splice f b x) atTop (𝓝 0) :=
  hb.2.congr' ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => (ite_eq_left ht).symm)

theorem splice_bot (b : Evolution ℂ) (hf : f.Attracted x) :
    Tendsto (splice f b x) atBot (𝓝 0) :=
  (hf.2.comp tendsto_neg_atBot_atTop).congr'
    ((eventually_lt_atBot (0:ℝ)).mono fun _ ht => (ite_eq_right ht.not_ge).symm)

theorem splice_ne (hr : Reverses f b) (hx : x ≠ 0)
    (hf : f.Attracted x) (hb : b.Attracted x) (t : ℝ) : splice f b x t ≠ 0 := by
  unfold splice
  split
  · rename_i h
    exact hr.symm.nonzero hx h (hb.1 _ h)
  · rename_i h
    have h' : 0 ≤ -t := by linarith
    exact hr.nonzero hx h' (hf.1 _ h')

theorem translate_on (hr : Reverses f b) (hc : ∀ t u, 0 ≤ u → b.live (splice f b x t) u) (hf : f.Attracted x)
    (t s : ℝ) (hs : 0 ≤ s) : b.run (splice f b x t) s = splice f b x (t+s) := by
  have hb : ∀ u, 0 ≤ u → b.live x u := fun u h => by simpa [splice,b.start] using hc 0 u h
  by_cases ht : 0 ≤ t
  · rw [splice,ite_eq_left ht,splice,ite_eq_left (add_nonneg ht hs)]
    exact (b.evolve _ _ _ ht hs (by exact ((b.existence x t s ht hs).mpr ⟨hb t ht,by simpa [splice,ht] using hc t s hs⟩))).symm
  rw [splice,ite_eq_right ht]
  have h₀ : 0 ≤ -t := by linarith
  by_cases hu : 0 ≤ t+s
  · have he := b.evolve (f.run x (-t)) (-t) (t+s) h₀ hu (by simpa only [splice,ite_eq_right ht] using hc t _ (add_nonneg h₀ hu))
    rw [show -t+(t+s) = s by ring,(hr.forward _ _ h₀ (hf.1 _ h₀)).2] at he
    rwa [splice,ite_eq_left hu]
  · rw [splice,ite_eq_right hu,hr.backward_from (hf.1 _ h₀) ⟨hs,by linarith⟩]
    congr 1
    ring

theorem injective_on (hr : Reverses f b) (hc : ∀ t u, 0 ≤ u → b.live (splice f b x t) u) (hx : x ≠ 0)
    (hf : f.Attracted x) (hb : b.Attracted x) : Function.Injective (splice f b x) := by
  have hne (s t : ℝ) (hst : s < t) : splice f b x s ≠ splice f b x t := by
    intro he
    have ht : Tendsto (fun u : ℝ => s+u) atTop atTop := by
      apply tendsto_atTop.2
      intro a
      filter_upwards [eventually_ge_atTop (a-s)] with u hu
      linarith
    have ha : b.Attracted (splice f b x s) :=
      ⟨hc s,((splice_top f hb).comp ht).congr' ((eventually_ge_atTop (0:ℝ)).mono
        fun u hu => (translate_on hr hc hf s u hu).symm)⟩
    have hp : b.Returns (splice f b x s) :=
      ⟨t-s,sub_pos.mpr hst,hc s _ (sub_nonneg.mpr hst.le),
        by rw [translate_on hr hc hf _ _ (sub_nonneg.mpr hst.le),add_sub_cancel,he]⟩
    exact hp.not_attracted (splice_ne hr hx hf hb s) ha
  intro s t h
  exact le_antisymm (le_of_not_gt fun h' => hne _ _ h' h.symm)
    (le_of_not_gt fun h' => hne _ _ h' h)

theorem deriv_on {G : ℂ → ℂ} (hr : Reverses f b) (hc : ∀ t u, 0 ≤ u → b.live (splice f b x t) u)
    (hf : f.Attracted x) (hg : b.Solves G) (t : ℝ) :
    HasDerivAt (splice f b x) (G (splice f b x t)) t := by
  let a := t-1
  have h : 0 < t-a := by unfold a; linarith
  have hd := hg (splice f b x a) (t-a) h.le (hc a _ h.le)
  have he := hd.scomp t ((hasDerivAt_id' t).sub_const a)
  rw [one_smul,translate_on hr hc hf _ _ h.le,add_sub_cancel] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show a < t by linarith)] with s hs
  rw [Function.comp_apply,translate_on hr hc hf _ _ (by exact sub_nonneg.mpr (le_of_lt hs)),
    add_sub_cancel]

theorem translate (hr : Reverses f b) (hc : b.ForwardComplete) (hf : f.Attracted x)
    (t s : ℝ) (hs : 0 ≤ s) : b.run (splice f b x t) s = splice f b x (t+s) :=
  translate_on hr (fun _ => hc _) hf t s hs

theorem splice_injective (hr : Reverses f b) (hc : b.ForwardComplete) (hx : x ≠ 0)
    (hf : f.Attracted x) (hb : b.Attracted x) : Function.Injective (splice f b x) :=
  injective_on hr (fun _ => hc _) hx hf hb

theorem splice_deriv {G : ℂ → ℂ} (hr : Reverses f b) (hc : b.ForwardComplete)
    (hf : f.Attracted x) (hg : b.Solves G) (t : ℝ) :
    HasDerivAt (splice f b x) (G (splice f b x t)) t :=
  deriv_on hr (fun _ => hc _) hf hg t

end Plane.Transverse
