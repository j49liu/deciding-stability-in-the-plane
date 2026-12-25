import Plane.Orbit

/-! # Horizontal perturbations with a frozen second coordinate -/
noncomputable section
namespace Plane.Horizontal
open Plane.ODE Set Filter Topology Metric

abbrev Pt := ℝ × ℝ
def field (f : Pt → ℝ) (z : Pt) : Pt := (f z,0)
def slice (f : Pt → ℝ) (y x : ℝ) := f (x,y)

variable {f : Pt → ℝ} {x y : ℝ} {X : ℝ → Pt} {γ : ℝ → ℝ}

theorem lift (h : Scalar.Trajectory (slice f y) x γ) :
    Solves (field f) (x,y) (fun t => (γ t,y)) :=
  ⟨by simp [h.1],fun t ht => (h.2 t ht).prodMk
    (hasDerivAt_const t y).hasDerivWithinAt⟩

theorem project (h : Solves (field f) (x,y) X) :
    Scalar.Trajectory (slice f y) x (fun t => (X t).1) ∧
    ∀ t, 0 ≤ t → (X t).2 = y := by
  have hy : Scalar.Trajectory (fun _ => 0) y (fun t => (X t).2) :=
    ⟨by simp [h.1],fun t ht => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt
      t (h.2 t ht)⟩
  have he := hy.unique (Scalar.constant_trajectory rfl) (LipschitzWith.const _).locallyLipschitz
  refine ⟨⟨by simp [h.1],fun t ht => ?_⟩,fun _ h => he h⟩
  have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht)
  change HasDerivWithinAt (fun t => (X t).1) (f (X t)) (Ici 0) t at hd
  change HasDerivWithinAt _ (f ((X t).1,y)) _ _
  rw [← show (X t).2 = y from he ht]
  exact hd

theorem inward (hl : ∀ y, LocallyLipschitz (slice f y))
    (h : ∀ r > (0:ℝ), ∀ᶠ y in 𝓝 0, 0 ≤ f (-r,y) ∧ f (r,y) ≤ 0) :
    LS (field f) := by
  intro ε he
  obtain ⟨r,hr,hε⟩ := exists_between he
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (h r hr)
  refine ⟨min r δ,lt_min hr hδ,?_⟩
  rintro ⟨x,y⟩ hz
  simp only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff,lt_min_iff] at hz
  have hx := (abs_lt.mp hz.1.1)
  have hm : x ∈ Icc (-r) r := ⟨hx.1.le,hx.2.le⟩
  obtain ⟨h₁,h₂⟩ := hd (y := y) (by simpa using hz.2.2)
  obtain ⟨γ,hγ⟩ := Scalar.exists_trajectory_of_trap (hl y) h₁ h₂ hm
  refine ⟨⟨_,lift hγ⟩,fun X hX t ht => ?_⟩
  obtain ⟨ha,hb⟩ := project hX
  have hh : |(X t).1| ≤ r := abs_le.mpr (ha.confined (hl y) h₁ h₂ hm ht)
  rw [Prod.norm_def,hb t ht,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_lt (hh.trans_lt hε) (hz.1.2.trans hε)

theorem outward (hl : ∀ y, LocallyLipschitz (slice f y))
    (h : ∀ x > (0:ℝ), x < 1 → ∀ᶠ y in 𝓝[>] 0, ∀ z ∈ Icc x 1, 0 < f (z,y)) :
    ¬ LS (field f) := by
  intro hs
  obtain ⟨δ,hδ,hd⟩ := hs 1 zero_lt_one
  obtain ⟨x,hx,hb⟩ := exists_between (lt_min hδ zero_lt_one)
  obtain ⟨y,hy,hy'⟩ := ((h x hx (lt_min_iff.mp hb).2).and
    (mem_nhdsWithin_of_mem_nhds (show Ioo (-δ) δ ∈ 𝓝 0 from
      Ioo_mem_nhds (by linarith) hδ) : ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioo (-δ) δ)).exists
  have hz : ‖(x,y)‖ < δ := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hx]
    exact max_lt (lt_min_iff.mp hb).1 (abs_lt.mpr hy')
  obtain ⟨⟨X,hX⟩,hc⟩ := hd _ hz
  have hp := (project hX).1
  apply hp.escape_pos (hl y).continuous (a := x) (b := 1) hy
  intro t ht
  have ha : 0 ≤ slice f y x := (hy x ⟨le_rfl,(lt_min_iff.mp hb).2.le⟩).le
  refine ⟨hp.lower (hl y) ha le_rfl hp.1.ge ht,?_⟩
  have hh := hc X hX t ht
  rw [Prod.norm_def,Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans (max_lt_iff.mp hh).1.le

end Plane.Horizontal
