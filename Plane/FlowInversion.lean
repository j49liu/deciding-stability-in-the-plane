import Plane.FlowReverse

/-!
# Escape, inversion, and homoclinic trajectories

The dynamical equivalence holds for arbitrary complete flows related by
inversion and time reversal, even when the original flow has no specified
rate of convergence. The argument also gives the obstruction at an
individual point, as used for the fixed basin.
-/

open Set Filter Metric Topology EuclideanGeometry

namespace Plane.Evolution

variable {E : Type*} [NormedAddCommGroup E] {f b g : Evolution E}

def ForwardComplete (f : Evolution E) : Prop := ∀ x t, 0 ≤ t → f.live x t

def Escapes (f : Evolution E) (x : E) : Prop :=
  (∀ t, 0 ≤ t → f.live x t) ∧ Tendsto (fun t => ‖f.run x t‖) atTop atTop

def BackwardTail (f : Evolution E) (x : E) : Prop :=
  ∃ y : ℝ → E, y 0 = x ∧ Tendsto y atTop (𝓝 0) ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → f.live (y t) (t-s) ∧ f.run (y t) (t-s) = y s

def Homoclinic (f : Evolution E) (x : E) : Prop :=
  x ≠ 0 ∧ f.Attracted x ∧ f.BackwardTail x

theorem BackwardTail.unstable {x : E} (h : f.BackwardTail x) (hx : x ≠ 0) : ¬ f.LS := by
  intro hs
  obtain ⟨y,h0,hy,htail⟩ := h
  obtain ⟨δ,hδ,hsmall⟩ := hs _ (norm_pos_iff.mpr hx)
  obtain ⟨s,hs',hs0⟩ := ((Metric.tendsto_nhds.mp hy δ hδ).and (eventually_ge_atTop 0)).exists
  rw [dist_zero_right] at hs'
  have h := (hsmall _ hs' s hs0).2
  have heq := (htail 0 s le_rfl hs0).2
  rw [sub_zero,h0] at heq
  rw [heq] at h
  exact lt_irrefl _ h

theorem global_attraction_iff {f : Evolution E} (ha : ∀ x, f.Attracted x) :
    (f.LAS ↔ f.LS) ∧ (f.GAS ↔ f.LS) :=
  ⟨⟨And.left,fun hs => ⟨hs,1,zero_lt_one,fun x _ => ha x⟩⟩,
    ⟨And.left,fun hs => ⟨hs,ha⟩⟩⟩

theorem GAS.bounded_images [ProperSpace E] (h : f.GAS) (r : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : E, ‖x‖ ≤ r → ∀ t : ℝ, 0 ≤ t → ‖f.run x t‖ ≤ M := by
  have hK := isCompact_closedBall (0 : E) r
  obtain ⟨N,hN⟩ := f.uniform_on_compact hK h.1 (fun x _ => h.2 x) zero_lt_one
  let K := closedBall (0 : E) r ×ˢ Icc (0 : ℝ) N
  have hc : IsCompact K := hK.prod isCompact_Icc
  have hsub : K ⊆ {p : E × ℝ | f.live p.1 p.2} := fun p hp => (h.2 _).1 _ hp.2.1
  obtain ⟨A,hA⟩ := (hc.image_of_continuousOn (f.continuous.mono hsub)).isBounded.exists_norm_le
  refine ⟨max A 1, lt_max_of_lt_right zero_lt_one,?_⟩
  intro x hx t ht
  have hx' := mem_closedBall_zero_iff.mpr hx
  rcases le_total t (N : ℝ) with he | he
  · apply le_trans _ (le_max_left _ _)
    exact hA _ ⟨(x,t), ⟨hx',ht,he⟩,rfl⟩
  · exact (hN t he x hx').2.le.trans (le_max_right _ _)

theorem Reverses.nonzero (h : Reverses f b) {x : E} (hx : x ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (hl : f.live x t) : f.run x t ≠ 0 := by
  intro hz
  have hcomp := (h.forward x t ht hl).2
  rw [hz, b.fixed _ ht] at hcomp
  exact hx hcomp.symm

variable [InnerProductSpace ℝ E]

noncomputable def invPoint (x : E) := inversion (0 : E) 1 x

@[simp] theorem invPoint_norm (x : E) : ‖invPoint x‖ = ‖x‖⁻¹ := by
  simpa [invPoint,dist_zero_right] using dist_inversion_center (0 : E) x 1

@[simp] theorem invPoint_twice (x : E) : invPoint (invPoint x) = x :=
  inversion_inversion _ one_ne_zero x

@[simp] theorem invPoint_zero_iff {x : E} : invPoint x = 0 ↔ x = 0 :=
  inversion_eq_center one_ne_zero

theorem invPoint_tendsto {y : ℝ → E} (h : Tendsto (fun t => ‖y t‖) atTop atTop) :
    Tendsto (fun t => invPoint (y t)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Function.comp_def, invPoint_norm] using tendsto_inv_atTop_zero.comp h

/-- The flow identity of Section 4, with `b` the backward flow of `f`.
The evolution `g` agrees with the inverted backward flow even at zero. -/
structure Inverted (f b g : Evolution E) : Prop where
  reverse : Reverses f b
  original : f.ForwardComplete
  backward : b.ForwardComplete
  inverted : g.ForwardComplete
  formula : ∀ x t, 0 ≤ t → g.run (invPoint x) t = invPoint (b.run x t)

theorem Inverted.attracted {x : E} (h : Inverted f b g) (he : b.Escapes x) :
    g.Attracted (invPoint x) := by
  refine ⟨h.inverted _, (invPoint_tendsto he.2).congr' ?_⟩
  exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht => (h.formula _ _ ht).symm

theorem Inverted.attracted_all (h : Inverted f b g) (he : ∀ x, x ≠ 0 → b.Escapes x) :
    ∀ x, g.Attracted x := by
  intro x
  by_cases hx : x = 0
  · subst x
    exact ⟨g.origin, tendsto_const_nhds.congr' <|
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht => (g.fixed _ ht).symm⟩
  · simpa using h.attracted (he (invPoint x) (mt invPoint_zero_iff.mp hx))

theorem Inverted.tail {x : E} (h : Inverted f b g) (he : f.Escapes x) :
    g.BackwardTail (invPoint x) := by
  refine ⟨fun t => invPoint (f.run x t),by simp [f.start],invPoint_tendsto he.2,?_⟩
  intro s t hs ht
  have hs' := sub_nonneg.mpr ht
  refine ⟨h.inverted _ _ hs',?_⟩
  rw [h.formula _ _ hs', h.reverse.backward_from (he.1 _ (hs.trans ht))
    (show t-s ∈ Icc (0 : ℝ) t from ⟨hs',sub_le_self _ hs⟩)]
  simp

theorem Inverted.homoclinic {x : E} (h : Inverted f b g) (hx : x ≠ 0)
    (he : f.Escapes x) (he' : b.Escapes x) : g.Homoclinic (invPoint x) :=
  ⟨mt invPoint_zero_iff.mp hx,h.attracted he',h.tail he⟩

theorem Inverted.stable [ProperSpace E] (h : Inverted f b g) (hf : f.GAS) : g.LS := by
  intro ε he
  obtain ⟨M,hM,hbound⟩ := hf.bounded_images ε⁻¹
  refine ⟨M⁻¹, inv_pos.mpr hM,?_⟩
  intro x hx t ht
  refine ⟨h.inverted _ _ ht,?_⟩
  by_cases hx0 : x = 0
  · simpa [hx0,g.fixed _ ht] using he
  have hlarge : M < ‖invPoint x‖ := by
    rw [invPoint_norm]
    exact (lt_inv_comm₀ (norm_pos_iff.mpr hx0) hM).mp hx
  have hstay : ε⁻¹ < ‖b.run (invPoint x) t‖ := by
    by_contra! hn
    have hsmall := hbound _ hn t ht
    rw [(h.reverse.backward _ _ ht (h.backward _ _ ht)).2] at hsmall
    exact not_le_of_gt hlarge hsmall
  have heq := h.formula (invPoint x) t ht
  rw [invPoint_twice] at heq
  rw [heq,invPoint_norm]
  exact (inv_lt_comm₀ ((inv_pos.mpr he).trans hstay) he).mpr hstay

theorem Inverted.equivalences [ProperSpace E] (h : Inverted f b g)
    (he : ∀ x, x ≠ 0 → b.Escapes x)
    (hd : ¬ f.GAS → ∃ x, x ≠ 0 ∧ f.Escapes x) :
    (g.LS ↔ f.GAS) ∧ (g.LAS ↔ f.GAS) ∧ (g.GAS ↔ f.GAS) := by
  have hls : g.LS ↔ f.GAS := by
    refine ⟨?_,h.stable⟩
    intro hs
    by_contra hn
    obtain ⟨x,hx,hesc⟩ := hd hn
    exact (h.tail hesc).unstable (mt invPoint_zero_iff.mp hx) hs
  obtain ⟨ha,hg⟩ := global_attraction_iff (h.attracted_all he)
  exact ⟨hls, ha.trans hls, hg.trans hls⟩

end Plane.Evolution
