import Plane.FlowPoles

/-!
# Periodic orbits and compact orientation tests

Here a positive-time return to a nonzero starting point is the
obstruction. Under the unique-equilibrium hypothesis such a point
is on a nonconstant periodic orbit. No lower bound on the return
time or the diameter is used.
-/

open Set Filter Metric Topology

namespace Plane.Evolution

variable {E : Type*} [NormedAddCommGroup E] {f b : Evolution E}

def Returns (f : Evolution E) (x : E) : Prop :=
  ∃ T : ℝ, 0 < T ∧ f.live x T ∧ f.run x T = x

def Acyclic (f : Evolution E) : Prop := ∀ x, x ≠ 0 → ¬ f.Returns x

theorem Returns.repeat {x : E} (h : f.Returns x) :
    ∃ T : ℝ, 0 < T ∧ ∀ n : ℕ, f.live x (n*T) ∧ f.run x (n*T) = x := by
  obtain ⟨T,hT,hl,hx⟩ := h
  refine ⟨T,hT,?_⟩
  intro n
  induction n with
  | zero => simpa [f.start] using (f.initial x)
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    have hl' := (f.existence x (n*T) T (by positivity) hT.le).mpr ⟨ih.1,by rwa [ih.2]⟩
    exact ⟨hl', by rw [f.evolve _ _ _ (by positivity) hT.le hl', ih.2,hx]⟩

theorem Returns.cluster {x : E} (h : f.Returns x) : MapClusterPt x atTop (f.run x) := by
  obtain ⟨T,hT,ht⟩ := h.repeat
  have hlim : Tendsto (f.run x ∘ fun n : ℕ => (n:ℝ)*T) atTop (𝓝 x) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (ht n).2.symm)
  exact MapClusterPt.of_comp (tendsto_natCast_atTop_atTop.atTop_mul_const hT) hlim.mapClusterPt

theorem Returns.not_attracted {x : E} (h : f.Returns x) (hx : x ≠ 0) :
    ¬ f.Attracted x := by
  intro ha
  have pos := norm_pos_iff.mpr hx
  obtain ⟨t,ht,ht'⟩ := ((h.cluster.frequently
    (show ∀ᶠ y in 𝓝 x, ‖x‖/2 < ‖y‖ from
      (isOpen_lt continuous_const continuous_norm).mem_nhds (half_lt_self pos))).and_eventually
        (ha.small (half_pos pos))).exists
  exact not_lt_of_ge ht.le ht'

theorem GAS.acyclic (h : f.GAS) : f.Acyclic :=
  fun x hx hp => hp.not_attracted hx (h.2 x)

theorem Reverses.returns_iff (hr : Reverses f b) (x : E) :
    f.Returns x ↔ b.Returns x := by
  constructor
  · rintro ⟨T,hT,hl,hx⟩
    exact ⟨T,hT,by simpa [hx] using hr.forward x T hT.le hl⟩
  · rintro ⟨T,hT,hl,hx⟩
    exact ⟨T,hT,by simpa [hx] using hr.backward x T hT.le hl⟩

theorem Reverses.acyclic_iff (hr : Reverses f b) :
    f.Acyclic ↔ b.Acyclic := by simp only [Acyclic,hr.returns_iff]

theorem Reverses.returns_of_twice (hr : Reverses f b) {x : E} {s t : ℝ}
    (hs : 0 ≤ s) (ht : s < t) (hl : f.live x t)
    (he : f.run x s = f.run x t) : f.Returns x := by
  have hts : s ≤ t := ht.le
  refine ⟨t-s, sub_pos.mpr ht,
    live_mono hl ⟨sub_nonneg.mpr hts,sub_le_self _ hs⟩,?_⟩
  rw [← hr.backward_from hl (show s ∈ Icc (0 : ℝ) t from ⟨hs,hts⟩),← he]
  exact (hr.forward _ _ hs (live_mono hl ⟨hs,hts⟩)).2

theorem ForwardComplete.cluster_forward (hf : f.ForwardComplete)
    {x y : E} (h : MapClusterPt y atTop (f.run x)) {t : ℝ} (ht : 0 ≤ t) :
    MapClusterPt (f.run y t) atTop (f.run x) := by
  refine mapClusterPt_iff_frequently.mpr fun U hU => frequently_atTop.mpr fun T => ?_
  have hlate : ∃ᶠ s in atTop, f.run (f.run x s) t ∈ U :=
    h.frequently ((continuous_at_time (hf y t ht)).preimage_mem_nhds hU)
  obtain ⟨s,hs,hs'⟩ := frequently_atTop.mp hlate (max T 0)
  have hs0 := (max_le_iff.mp hs).2
  refine ⟨s+t,by linarith [(max_le_iff.mp hs).1],?_⟩
  rwa [f.evolve _ _ _ hs0 ht (hf _ _ (add_nonneg hs0 ht))]

theorem Reverses.cluster_backward (hr : Reverses f b) (hf : f.ForwardComplete)
    (hb : b.ForwardComplete) {x y : E} (h : MapClusterPt y atTop (f.run x))
    {t : ℝ} (ht : 0 ≤ t) : MapClusterPt (b.run y t) atTop (f.run x) := by
  refine mapClusterPt_iff_frequently.mpr fun U hU => frequently_atTop.mpr fun T => ?_
  have hlate : ∃ᶠ s in atTop, b.run (f.run x s) t ∈ U :=
    h.frequently ((continuous_at_time (hb y t ht)).preimage_mem_nhds hU)
  obtain ⟨s,hs,hs'⟩ := frequently_atTop.mp hlate (max T 0 + t)
  have hts : t ≤ s := by linarith [le_max_right T 0]
  refine ⟨s-t,by linarith [le_max_left T 0],?_⟩
  rwa [← hr.backward_from (hf _ _ (ht.trans hts)) (show t ∈ Icc (0 : ℝ) s from ⟨ht,hts⟩)]

end Plane.Evolution
