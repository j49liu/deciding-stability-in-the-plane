import Plane.FlowTime
import Plane.PoleRaysFlow
import Plane.FlowPeriodic

/-!
# Time change on the maximal domain

On a given finite solution arc, integrate reciprocal speed along
the arc. Extend the integrand by its endpoint values so that the
inverse clock has a two-sided derivative even at the endpoints.
The new arc witnesses existence for the new time interval.
The argument concerns finite arcs and also covers incomplete flows.
-/
noncomputable section
namespace Plane.LocalFlow
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : E → E} {c : E → ℝ} {γ : ℝ → E} {x : E} {t : ℝ}

theorem Arc.retime (h : Arc F x t γ) (ht : 0 < t) (hc : Continuous c) (hp : ∀ z, 0 < c z)
    (he : ∀ z, G z = c z • F z) :
    ∃ s : ℝ, 0 < s ∧ ∃ δ, Arc G x s δ ∧ δ s = γ t := by
  let p (u : ℝ) := max 0 (min t u)
  have hs (u : ℝ) : p u ∈ uIcc 0 t := by
    rw [uIcc_of_le ht.le]
    exact ⟨le_max_left ..,max_le ht.le (min_le_left ..)⟩
  let v (u : ℝ) := (c (γ (p u)))⁻¹
  have hv : Continuous v :=
    (hc.comp (h.continuous.comp_continuous (by unfold p; fun_prop) hs)).inv₀
      (fun _ => (hp _).ne')
  let T (u : ℝ) := ∫ s in (0:ℝ)..u, v s
  have hT (u : ℝ) : HasStrictDerivAt T (v u) u := hv.integral_hasStrictDerivAt 0 u
  have hvp (u : ℝ) : 0 < v u := inv_pos.mpr (hp _)
  have hm : StrictMono T := strictMono_of_deriv_pos fun u => by
    rw [(hT u).hasDerivAt.deriv]
    exact hvp _
  have h₀ : T 0 = 0 := by simp [T]
  have h₁ : 0 < T t := h₀ ▸ hm ht
  let S := Function.invFun T
  have hinv (u : ℝ) : S (T u) = u := Function.leftInverse_invFun hm.injective u
  have hd (u : ℝ) : HasDerivAt S (v u)⁻¹ (T u) :=
    ((hT u).to_local_left_inverse (hvp u).ne' (Eventually.of_forall hinv)).hasDerivAt
  refine ⟨T t,h₁,γ ∘ S,⟨?_,?_⟩,by simp only [Function.comp_apply,hinv]⟩
  · simp only [Function.comp_apply,show S 0 = 0 by simpa only [h₀] using hinv 0,h.start]
  intro u hu
  have hct : Continuous T := continuous_iff_continuousAt.mpr fun s =>
    (hT s).hasDerivAt.continuousAt
  rw [uIcc_of_le h₁.le,← h₀] at hu
  obtain ⟨s,hs',rfl⟩ := intermediate_value_Icc ht.le hct.continuousOn hu
  have he' : p s = s := by simp [p,min_eq_right hs'.2,max_eq_right hs'.1]
  have hγ := h.solve s (by rwa [uIcc_of_le ht.le])
  have hγ₀ : HasDerivAt γ (F (γ s)) (S (T s)) := by rwa [hinv]
  have hγ' := hγ₀.scomp (T s) (hd s)
  simpa only [Function.comp_apply,hinv,v,he',inv_inv,he] using hγ'

variable [FiniteDimensional ℝ E] [HasContDiffBump E] [CompleteSpace E]
  (hf : LocallyLipschitz F) (hf₀ : F 0 = 0) (hg : LocallyLipschitz G) (hg₀ : G 0 = 0)

theorem retime (hc : Continuous c) (hp : ∀ z, 0 < c z)
    (he : ∀ z, G z = c z • F z) (ht : 0 < t) (hl : (evolution_lip hf hf₀).live x t) :
    ∃ s, 0 < s ∧ (evolution_lip hg hg₀).live x s ∧
      (evolution_lip hg hg₀).run x s = (evolution_lip hf hf₀).run x t := by
  obtain ⟨γ,hγ⟩ := (show Live F x t from hl)
  obtain ⟨s,hs,δ,hδ,he'⟩ := hγ.retime ht hc hp he
  exact ⟨s,hs,⟨δ,hδ⟩,(hδ.value hg).trans (he'.trans (hγ.value hf).symm)⟩

theorem follows_speed (hc : Continuous c) (hp : ∀ z, 0 < c z)
    (he : ∀ z, G z = c z • F z) :
    (evolution_lip hf hf₀).Follows (evolution_lip hg hg₀) := by
  intro x t ht hl
  rcases ht.eq_or_lt with h | h
  · subst t
    exact ⟨0,le_rfl,(evolution_lip hg hg₀).initial x,by simp [Evolution.start]⟩
  obtain ⟨s,hs,hl',he'⟩ := retime hf hf₀ hg hg₀ hc hp he h hl
  exact ⟨s,hs.le,hl',he'⟩

theorem returns_speed (hc : Continuous c) (hp : ∀ z, 0 < c z)
    (he : ∀ z, G z = c z • F z) (h : (evolution_lip hf hf₀).Returns x) :
    (evolution_lip hg hg₀).Returns x := by
  obtain ⟨t,ht,hl,hx⟩ := h
  obtain ⟨s,hs,hl',he'⟩ := retime hf hf₀ hg hg₀ hc hp he ht hl
  exact ⟨s,hs,hl',he'.trans hx⟩

theorem speed_change (hc : Continuous c) (hp : ∀ z, 0 < c z)
    (he : ∀ z, G z = c z • F z) :
    (evolution_lip hf hf₀).SameOrbits (evolution_lip hg hg₀) ∧
    (∀ x, (evolution_lip hf hf₀).Returns x ↔ (evolution_lip hg hg₀).Returns x) := by
  have hc' := hc.inv₀ (fun z => (hp z).ne')
  have hp' (z : E) := inv_pos.mpr (hp z)
  have he' (z : E) : F z = (c z)⁻¹ • G z := by
    rw [he,inv_smul_smul₀ (hp z).ne']
  exact ⟨⟨follows_speed hf hf₀ hg hg₀ hc hp he,follows_speed hg hg₀ hf hf₀ hc' hp' he'⟩,
    fun _ => ⟨returns_speed hf hf₀ hg hg₀ hc hp he,returns_speed hg hg₀ hf hf₀ hc' hp' he'⟩⟩

end Plane.LocalFlow
