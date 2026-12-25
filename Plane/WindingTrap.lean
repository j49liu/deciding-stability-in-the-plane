import Plane.WindingIndex

/-! # Trapping by arbitrarily small cycles

An isolated zero suffices. Solutions may be incomplete outside the
trapping neighborhood.
-/
namespace Plane.Winding
open Set Complex Filter Topology Evolution
variable {f b : Evolution ℂ} {F : ℂ → ℂ} {x : ℂ} {R : ℝ}

theorem surrounds (hr : f.Reverses b) (hc : ∀ t, 0 ≤ t → f.live x t)
    (hg : f.Solves F) (hF : Continuous F) (hn : ∀ z, z ≠ 0 → ‖z‖ < R → F z ≠ 0)
    (hx : x ≠ 0) (hp : f.Returns x) (hb : ∀ t, 0 ≤ t → ‖f.run x t‖ < R) :
    ∃ T, 0 < T ∧ f.run x T = x ∧ ¬ Null T (f.run x) := by
  have h0 : F x ≠ 0 := hn x hx (by simpa [f.start] using hb 0 le_rfl)
  obtain ⟨T,ht,he,hi⟩ := least_period hr hc hg h0 hp
  have ha (t : ℝ) (h : 0 ≤ t) := hg x t h (hc t h)
  have hγ : ContinuousOn (f.run x) (Ici 0) :=
    fun t h => (ha t h).continuousAt.continuousWithinAt
  have hv (t : ℝ) (h : 0 ≤ t) : f.run x (T+t) = f.run x t := by
    rw [f.evolve _ _ _ ht.le h (hc _ (add_nonneg ht.le h)),he]
  refine ⟨T,ht,he,fun h => turning ht (hF.comp_continuousOn hγ) ha
    (fun t h' => hn _ (hr.nonzero hx h' (hc _ h')) (hb _ h')) hv
    (fun t h' => congrArg F (hv _ h')) hi ?_⟩
  exact h.comp_disk ht.le (fun _ h' => hb _ h'.1) hF hn

theorem trap {T : ℝ} (hrv : f.Reverses b) (hx : x ≠ 0) (hc : ∀ t, 0 ≤ t → f.live x t)
    (ht : 0 < T) (he : f.run x T = x) (hz : ¬ Null T (f.run x))
    (hb : ∀ t, 0 ≤ t → ‖f.run x t‖ < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℂ, ‖y‖ < δ → ∀ u, 0 ≤ u → f.live y u ∧ ‖f.run y u‖ < R := by
  have hγ := continuous_run (hc T ht.le)
  have he' := (f.start x).trans he.symm
  obtain ⟨t,ht',hm⟩ := isCompact_Icc.exists_isMinOn ⟨0,left_mem_Icc.mpr ht.le⟩ hγ.norm
  refine ⟨‖f.run x t‖,norm_pos_iff.mpr (hrv.nonzero hx ht'.1 (hc _ ht'.1)),fun y hy => ?_⟩
  have hu (u) (h : 0 ≤ u) (hl : f.live y u) : ‖f.run y u‖ < R := by
    by_contra! hu
    have ha := outside ht.le hγ he' (fun s hs => (hb _ hs.1).trans_le hu)
    have hn (r) (hr : r ∈ Icc 0 T) (s) (hs : s ∈ Icc 0 u) : f.run x r ≠ f.run y s := by
      intro hh
      have h' := f.evolve y s (u-s) hs.1 (sub_nonneg.mpr hs.2) (by simpa using hl)
      rw [add_sub_cancel,← hh,← f.evolve _ _ _ hr.1 (sub_nonneg.mpr hs.2)
        (hc _ (add_nonneg hr.1 (sub_nonneg.mpr hs.2)))] at h'
      rw [h'] at hu
      exact (hb _ (add_nonneg hr.1 (sub_nonneg.mpr hs.2))).not_ge hu
    have hb' := path ht.le h hγ (continuous_run hl) he' hn ha
    rw [f.start] at hb'
    have hh := path ht.le zero_le_one hγ (δ := fun s : ℝ => s • y)
      (by fun_prop) he' (by
        intro r hr s hs heq
        have hle := hy.trans_le (hm hr)
        change ‖y‖ < ‖f.run x r‖ at hle
        rw [heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1] at hle
        exact hle.not_ge (mul_le_of_le_one_left (norm_nonneg _) hs.2)) (by simpa)
    exact hz (by simpa using hh)
  intro u h
  have hl := f.continuation y R (fun t h' h'' => (hu t h' h'').le) u h
  exact ⟨hl,hu _ h hl⟩

theorem trapping (hr : f.Reverses b) (hg : f.Solves F) (hF : Continuous F)
    (hR : 0 < R) (hn : ∀ z, z ≠ 0 → ‖z‖ < R → F z ≠ 0) (hp : f.SmallCycles) : f.LS := by
  intro ε hε
  obtain ⟨x,hx,hp,hb⟩ := hp (min R ε) (lt_min hR hε)
  have hc := f.continuation x R (fun t h _ => ((lt_min_iff.mp (hb t h)).1).le)
  obtain ⟨T,ht,he,hz⟩ := surrounds hr hc hg hF hn hx hp
    (fun t h => (lt_min_iff.mp (hb t h)).1)
  exact trap hr hx hc ht he hz (fun t h => (lt_min_iff.mp (hb t h)).2)

end Plane.Winding
