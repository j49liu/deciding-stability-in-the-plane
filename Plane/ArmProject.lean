import Plane.ArmProjectSplit
import Plane.BlowupLiftTaylor

/-! # Analytic arms of the zero set of a planar germ -/

noncomputable section
namespace Plane.Resolve.Arm
open Euler.Net AlgebraicSeries BlowupJet Filter Topology Set

variable {A : Jet} {F : GermMap} {b : Bool} {n : ℕ}

theorem family_of_level (h : Level n A F b) (hf : Expansion A F) :
    ∃ C, Family (some b) F C := by
  induction n generalizing A F b with
  | zero => exact terminal hf h
  | succ n ih =>
    rw [Level] at h
    rcases h with hh|⟨_,m,ho,hs⟩
    · exact terminal hf hh
    apply split ho
    intro s c hc
    obtain ⟨G,hg,ht,hl⟩ := hs s c hc
    exact ⟨G,hg,ht,ih hl hg⟩

theorem family_of_expansion (hf : Expansion A F) (hn : A ≠ 0) :
    ∃ C, Family none F C := by
  obtain ⟨m,n,ho,hs⟩ := resolve hf hn
  apply split ho
  intro s c hc
  obtain ⟨G,hg,ht,hl⟩ := hs s c hc
  exact ⟨G,hg,ht,family_of_level hl hg⟩

theorem family (hf : AnalyticAt ℝ F 0) (hn : ¬ F =ᶠ[𝓝 0] 0) :
    ∃ C, Family none F C := by
  obtain ⟨A,ha⟩ := BlowupLift.Taylor.of_analytic hf
  apply family_of_expansion ha
  rintro rfl
  apply hn
  filter_upwards [ha] with z hz
  rw [show term 0 z = 0 by funext i; simp [term]] at hz
  exact hz.unique hasSum_zero

/-- Each signed parameter gives one point of an arm. The same radius
works for every branch and for every pair of parameters. -/
structure Parametrizes (F : GermMap) (C : Set (ℝ → Pt)) (r : ℝ) : Prop where
  finite : C.Finite
  pos : 0 < r
  center : ∀ γ ∈ C, γ 0 = 0
  analytic : ∀ γ ∈ C, AnalyticOnNhd ℝ γ (Ioo (-r) r)
  inside : ∀ γ ∈ C, ∀ t ∈ Ioo (-r) r, t ≠ 0 → γ t ≠ 0 ∧ F (γ t) = 0
  separate : ∀ γ ∈ C, ∀ η ∈ C, ∀ t ∈ Ioo (-r) r, ∀ u ∈ Ioo (-r) r,
    t ≠ 0 → γ t = η u → γ = η ∧ t = u
  covers : ∀ ε ∈ Ioc (0:ℝ) r, ∀ᶠ z in 𝓝 (0:Pt), z ≠ 0 →
    (F z = 0 ↔ ∃ γ ∈ C, ∃ t ∈ Ioo (-ε) ε, γ t = z)

variable {C : Set (ℝ → Pt)} {r : ℝ}

theorem Family.uniform (h : Family none F C) : ∃ r, Parametrizes F C r := by
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), ∀ γ ∈ C, AnalyticAt ℝ γ t ∧
      (t ≠ 0 → γ t ≠ 0 ∧ F (γ t) = 0) := by
    apply (eventually_all_finite h.finite).mpr
    intro γ hγ
    exact (h.branch _ hγ).analytic.eventually_analyticAt.and (h.branch _ hγ).inside
  have hs : ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), ∀ γ ∈ C, ∀ η ∈ C,
      p.1 ≠ 0 → γ p.1 = η p.2 → γ = η ∧ p.1 = p.2 := by
    apply (eventually_all_finite h.finite).mpr
    intro γ hγ
    exact (eventually_all_finite h.finite).mpr (h.separate γ hγ)
  obtain ⟨d,hd,hb'⟩ := Metric.eventually_nhds_iff.mp hb
  obtain ⟨e,he,hs'⟩ := Metric.eventually_nhds_iff.mp hs
  let r := min d e
  have hh {t : ℝ} (ht : t ∈ Ioo (-r) r) : dist t 0 < d ∧ dist t 0 < e := by
    rw [dist_zero_right,Real.norm_eq_abs]
    exact lt_min_iff.mp (abs_lt.mpr ht)
  refine ⟨r,h.finite,lt_min hd he,fun _ hγ => (h.branch _ hγ).center,
    fun γ hγ _ ht => (hb' (hh ht).1 γ hγ).1,
    fun γ hγ _ ht => (hb' (hh ht).1 γ hγ).2,?_,?_⟩
  · intro γ hγ η hη t ht u hu
    have htu : dist (t,u) ((0,0) : ℝ × ℝ) < e := by
      rw [Prod.dist_eq]
      exact max_lt (hh ht).2 (hh hu).2
    exact hs' htu γ hγ η hη
  intro ε hε
  filter_upwards [h.covers ε hε.1] with z hz hn
  constructor
  · intro h0
    obtain ⟨γ,hγ,t,_,ht,heq⟩ := hz hn h0
    exact ⟨γ,hγ,t,abs_lt.mp ht,heq⟩
  rintro ⟨γ,hγ,t,ht,rfl⟩
  have ht' : t ∈ Ioo (-r) r := abs_lt.mp ((abs_lt.mpr ht).trans_le hε.2)
  exact ((hb' (hh ht').1 γ hγ).2 (fun heq => hn (heq ▸ (h.branch γ hγ).center))).2

/-- Every nonzero analytic germ has finitely many signed analytic
parametrizations, and their half-branches are disjoint near zero. -/
theorem parametrize (hf : AnalyticAt ℝ F 0) (hn : ¬ F =ᶠ[𝓝 0] 0) :
    ∃ C r, Parametrizes F C r := by
  obtain ⟨C,hC⟩ := family hf hn
  exact ⟨C,hC.uniform⟩

namespace Parametrizes
variable (h : Parametrizes F C r) {γ η : ℝ → Pt}
include h

theorem injective (hγ : γ ∈ C) : InjOn γ (Ioo (-r) r) := by
  intro t ht u hu he
  by_cases hn : t = 0
  · by_cases hu' : u = 0
    · exact hn.trans hu'.symm
    exact (h.separate γ hγ γ hγ _ hu _ ht hu' he.symm).2.symm
  exact (h.separate γ hγ γ hγ _ ht _ hu hn he).2

theorem halves (hγ : γ ∈ C) :
    Disjoint (γ '' Ioo 0 r) (γ '' Ioo (-r) 0) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,he⟩
  have hv : t = u := h.injective hγ
    ⟨(neg_lt_zero.mpr h.pos).trans ht.1,ht.2⟩ ⟨hu.1,hu.2.trans h.pos⟩ he.symm
  exact (hu.2.trans ht.1).ne hv.symm

theorem disjoint (hγ : γ ∈ C) (hη : η ∈ C) (hne : γ ≠ η) :
    Disjoint (γ '' (Ioo (-r) r \ {0})) (η '' (Ioo (-r) r \ {0})) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,he⟩
  exact hne (h.separate γ hγ η hη t ht.1 u hu.1 ht.2 he.symm).1

theorem nonconstant (hγ : γ ∈ C) : ¬ γ =ᶠ[𝓝 0] 0 := by
  intro he
  obtain ⟨t,ht,heq⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 r from
    Ioo_mem_nhdsGT h.pos).and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact (h.inside γ hγ t ⟨(neg_lt_zero.mpr h.pos).trans ht.1,ht.2⟩ ht.1.ne').1 heq

theorem zero_set (hz : F 0 = 0) : ∀ᶠ z in 𝓝 (0:Pt),
    F z = 0 ↔ z = 0 ∨ ∃ γ ∈ C, ∃ t ∈ Ioo (-r) r, γ t = z := by
  filter_upwards [h.covers r ⟨h.pos,le_rfl⟩] with z he
  by_cases h0 : z = 0
  · simp [h0,hz]
  exact (he h0).trans (or_iff_right h0).symm

theorem nonempty (hz : F 0 = 0) (hn : ¬ Isolates.Isolated F) : C.Nonempty := by
  by_contra hempty
  apply hn
  apply (avoids_root hz).mp
  filter_upwards [h.covers r ⟨h.pos,le_rfl⟩] with z he hne h0
  obtain ⟨γ,hγ,_⟩ := (he hne).mp h0
  exact hempty ⟨γ,hγ⟩

end Parametrizes

end Plane.Resolve.Arm
