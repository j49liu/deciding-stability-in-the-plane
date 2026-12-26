import Plane.ArmProject
import Plane.FoliateNeg
import Plane.SectorFan
import Plane.SectorSeparateFan

/-! # A fan for the nonisolated equilibria of an analytic planar field -/
noncomputable section
namespace Plane.Sector
open Filter Topology Set Euler.Net Slit Monodromy
open Escape (coords)
open Resolve.Arm (Parametrizes)

variable {X : ℂ → ℂ} {C : Set (ℝ → Pt)} {a : ℝ}

/-- Both signs of the analytic parameter give positive half-branches. -/
private def half (i : C × Bool) (t : ℝ) : ℂ :=
  coords.symm (i.1.val (if i.2 then -t else t))

private theorem signed {b t : ℝ} (s : Bool) (ht : t ∈ Ioo 0 b) :
    (if s then -t else t) ∈ Ioo (-b) b ∧ (if s then -t else t) ≠ 0 := by
  obtain ⟨ht,hb⟩ := ht
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true,mem_Ioo] <;>
    constructor <;> first | constructor <;> linarith | linarith

private theorem half_analytic (h : Parametrizes (pointField X) C a) (i : C × Bool) :
    AnalyticAt ℝ (half i) 0 := by
  have hc := h.analytic _ i.1.property 0 ⟨neg_lt_zero.mpr h.pos,h.pos⟩
  let p := fun t : ℝ => if i.2 then -t else t
  have hp : AnalyticAt ℝ p 0 := by
    by_cases hi : i.2 = true
    · simp only [p,hi,ite_true]
      exact analyticAt_id.neg
    simp only [p,hi]
    exact analyticAt_id
  have hp₀ : p 0 = 0 := by simp [p]
  exact (coords.symm.analyticAt _).comp (hc.comp_of_eq hp hp₀)

private theorem half_radial (h : Parametrizes (pointField X) C a) (i : C × Bool) :
    ∃ v b, Radial (half i) v b := by
  apply radial (half_analytic h i)
  · simp [half,h.center _ i.1.property]
  intro hn
  obtain ⟨t,ht,he⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 a from
    Ioo_mem_nhdsGT h.pos).and (hn.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨hs,hn'⟩ := signed i.2 ht
  exact (h.inside _ i.1.property _ hs hn').1 (coords.symm.map_eq_zero_iff.mp he)

private theorem two_halves (h : Parametrizes (pointField X) C a) (γ : C)
    {v : C × Bool → ℝ → ℂ} {b : C × Bool → ℝ}
    (hv : ∀ i, Radial (half i) (v i) (b i)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), v (γ,false) r ≠ v (γ,true) r := by
  filter_upwards [(hv (γ,false)).eventually_covers h.pos,
    (hv (γ,true)).eventually_covers h.pos] with r hp hn he
  obtain ⟨t,ht,_,ht'⟩ := hp
  obtain ⟨s,hs,_,hs'⟩ := hn
  have heq : γ.val t = γ.val (-s) := coords.symm.injective
    (ht'.trans ((congrArg (fun d => pt d r) he).trans hs'.symm))
  exact Set.disjoint_left.mp (h.halves γ.property) ⟨t,ht,rfl⟩
    ⟨-s,⟨neg_lt_neg hs.2,neg_lt_zero.mpr hs.1⟩,heq.symm⟩

private theorem half_coverage [Finite C] (h : Parametrizes (pointField X) C a)
    {v : C × Bool → ℝ → ℂ} {b : C × Bool → ℝ}
    (hv : ∀ i, Radial (half i) (v i) (b i)) :
    ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → (X z = 0 ↔ ∃ i, On (v i ‖z‖) z) := by
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, t ∈ Ioo 0 (b i) :=
    eventually_all.mpr fun i => Ioo_mem_nhdsGT (hv i).pos
  obtain ⟨ε,hε,hb⟩ := (hu.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 a from
    Ioo_mem_nhdsGT h.pos)).exists
  have hc : Tendsto coords (𝓝 (0:ℂ)) (𝓝 0) := by simpa using coords.continuousAt.tendsto (x := 0)
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i,
      ∃ t ∈ Ioo 0 ε, ‖half i t‖ = r ∧ half i t = pt (v i r) r :=
    eventually_all.mpr fun i => (hv i).eventually_covers hb.1
  obtain ⟨d,hd,hd'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  filter_upwards [hc.eventually (h.covers ε ⟨hb.1,hb.2.le⟩),Metric.ball_mem_nhds (0:ℂ)
    (mem_Ioi.mp hd)] with z hz hzd hn
  have hn' : coords z ≠ 0 := mt coords.map_eq_zero_iff.mp hn
  have hz' := hz hn'
  rw [pointField_coords,coords.map_eq_zero_iff] at hz'
  rw [hz']
  constructor
  · rintro ⟨γ,hγ,t,ht,ht'⟩
    have ht₀ : t ≠ 0 := fun h' => hn' (ht'.symm.trans (h' ▸ h.center _ hγ))
    let i : C × Bool := (⟨γ,hγ⟩,decide (t < 0))
    have heq : half i |t| = z := by
      have hs : (if decide (t < 0) then -|t| else |t|) = t := by
        rcases lt_or_ge t 0 with h|h
        · simp [h,abs_of_neg h]
        simp [not_lt.mpr h,abs_of_nonneg h]
      change coords.symm (γ (if decide (t < 0) then -|t| else |t|)) = z
      rw [hs,ht',coords.symm_apply_apply]
    have hh := (hv i).point |t| ⟨abs_nonneg _,((abs_lt.mpr ht).trans (hε i).2).le⟩
    rw [heq] at hh
    exact ⟨i,‖z‖,norm_pos_iff.mpr hn,hh⟩
  rintro ⟨i,s,hs,hz''⟩
  have heq : ‖z‖ = s := (congrArg norm hz'').trans (norm_pt ((hv i).unit _ (norm_nonneg _)) hs.le)
  obtain ⟨t,ht,_,ht'⟩ := hd' ⟨norm_pos_iff.mpr hn,(mem_ball_zero_iff.mp hzd).le⟩ i
  rw [← heq] at hz''
  refine ⟨_,i.1.property,_,(signed i.2 ht).1,?_⟩
  exact coords.symm.injective ((ht'.trans hz''.symm).trans (coords.symm_apply_apply z).symm)


/-- At a nonisolated equilibrium of a nonzero analytic germ, all nearby
nonzero equilibria form a finite fan with at least two arms. -/
theorem analytic_fan {X : ℂ → ℂ} (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0)
    (hn : ¬ X =ᶠ[𝓝 0] 0) (hi : ¬ Cycle.Isolated X) (R : ℝ) (hR : 0 < R) :
    ∃ (r : ℝ) (m : ℕ) (P : Fan (Fin m) r), 0 < r ∧ r ≤ R ∧ 0 < m ∧
      ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → (X z = 0 ↔ Monodromy.On (P.base ‖z‖) z ∨
        ∃ i, Monodromy.On (P.arm i ‖z‖) z) := by
  classical
  have hf : AnalyticAt ℝ (pointField X) 0 :=
    (coords.analyticAt _).comp (ha.comp_of_eq (coords.symm.analyticAt _) (map_zero _))
  have hne : ¬ pointField X =ᶠ[𝓝 0] 0 := by
    intro h
    have hc : Tendsto coords (𝓝 (0:ℂ)) (𝓝 0) := by
      simpa using coords.continuousAt.tendsto (x := 0)
    apply hn
    filter_upwards [hc.eventually h] with z hz'
    exact coords.map_eq_zero_iff.mp ((pointField_coords X z).symm.trans hz')
  obtain ⟨C,a,h⟩ := Resolve.Arm.parametrize hf hne
  obtain ⟨γ,hγ⟩ := h.nonempty (by simp [pointField,hz])
    (fun hi' => hi ((Foliate.isolated_pointField X).mp hi').2)
  let _ : Fintype C := h.finite.fintype
  choose v b hv using half_radial h
  let L := (Finset.univ : Finset (C × Bool)).toList.map v
  have hL (w : ℝ → ℂ) : w ∈ L ↔ ∃ i, v i = w := by simp [L]
  have haL : ∀ w ∈ L, ∃ δ d, Radial δ w d ∧ AnalyticAt ℝ δ 0 := by
    intro w hw
    obtain ⟨i,rfl⟩ := (hL w).mp hw
    exact ⟨_,_,hv i,half_analytic h i⟩
  have h₂ : ∃ᶠ r in 𝓝[>] (0:ℝ), ∃ p ∈ L, ∃ q ∈ L, p r ≠ q r := by
    apply Eventually.frequently
    filter_upwards [two_halves h ⟨γ,hγ⟩ hv] with r hr
    exact ⟨_,(hL _).mpr ⟨_,rfl⟩,_,(hL _).mpr ⟨_,rfl⟩,hr⟩
  obtain ⟨B,m,P,hB,hm,_,_,he⟩ := fan_of_list L haL h₂
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp (half_coverage h hv)
  let r := min B (min d R)
  have hr : 0 < r := lt_min hB (lt_min hd hR)
  have hrB : r ≤ B := min_le_left _ _
  have hrd : r ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hrR : r ≤ R := (min_le_right _ _).trans (min_le_right _ _)
  have heq : (P.shrink hrB).Equilibria X := by
    refine (P.shrink hrB).equilibria_of_list (L := L)
      (fun s hs => he s ⟨hs.1,hs.2.trans_le hrB⟩) ?_
    intro z hzr
    have hh := hd' (y := z) (by rw [dist_zero_right]; exact hzr.2.trans_le hrd)
      (norm_pos_iff.mp hzr.1)
    rw [hh]
    constructor
    · rintro ⟨i,hon⟩
      exact ⟨v i,(hL _).mpr ⟨i,rfl⟩,hon⟩
    rintro ⟨w,hw,hon⟩
    obtain ⟨i,rfl⟩ := (hL w).mp hw
    exact ⟨i,hon⟩
  exact ⟨r,m,P.shrink hrB,hr,hrR,hm,fun z hn hz => heq z ⟨norm_pos_iff.mpr hn,hz⟩⟩

end Plane.Sector
