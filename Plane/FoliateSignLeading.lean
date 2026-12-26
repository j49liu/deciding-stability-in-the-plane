import Plane.FoliateSignJet

/-! # A one-sided analytic sign is the sign of a finite derivative -/
noncomputable section
namespace Plane.Foliate.Sign
open Filter Topology

private theorem leading {m : ℕ} {g f : ℝ → ℝ} (ha : AnalyticAt ℝ g 0)
    (h : ∀ᶠ x in 𝓝 (0:ℝ), f x = x^m * g x) :
    iteratedDeriv m f 0 = (m.factorial:ℝ) * g 0 := by
  have he : f =ᶠ[𝓝 0] (fun x => x^m) * g := h
  rw [he.iteratedDeriv_eq m,iteratedDeriv_mul (by fun_prop) ha.contDiffAt]
  rw [Finset.sum_eq_single m]
  · rw [iteratedDeriv_fun_pow_zero]
    simp
  · intro i _ hi
    rw [iteratedDeriv_fun_pow_zero]
    simp [hi]
  · simp

theorem factorial_pos_iff (t u : ℝ) (n : ℕ) :
    0 < t * ((n.factorial:ℝ) * u) ↔ 0 < t * u := by
  rw [mul_left_comm,mul_pos_iff_of_pos_left (by positivity)]

theorem positive_iff {f : ℝ → ℝ} {t : ℝ} (hf : AnalyticAt ℝ f 0) (ht : t ≠ 0) :
    (∀ᶠ x in 𝓝[>] (0:ℝ), 0 < t * f x) ↔
      ∃ n : ℕ, (∀ i < n, iteratedDeriv i f 0 = 0) ∧ 0 < t * iteratedDeriv n f 0 := by
  constructor
  · intro h
    have hn : ¬ ∀ᶠ x in 𝓝 (0:ℝ), f x = 0 := by
      intro hz
      obtain ⟨x,hx,hx'⟩ := (h.and (hz.filter_mono nhdsWithin_le_nhds)).exists
      simp [hx'] at hx
    obtain ⟨n,g,hg,hg0,he⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
    simp only [sub_zero,smul_eq_mul] at he
    refine ⟨n,(vanish_iff hf).mp ⟨g,hg,he⟩,?_⟩
    rw [leading hg he,factorial_pos_iff]
    by_contra hh
    have hneg : t * g 0 < 0 := lt_of_le_of_ne (le_of_not_gt hh) (mul_ne_zero ht hg0)
    have hu : ∀ᶠ x in 𝓝 (0:ℝ), t * g x < 0 :=
      (continuousAt_const.mul hg.continuousAt).tendsto.eventually (gt_mem_nhds hneg)
    have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
    obtain ⟨x,⟨hx,hx'⟩,hy,hy'⟩ :=
      ((h.and hp).and ((he.and hu).filter_mono nhdsWithin_le_nhds)).exists
    rw [hy,mul_left_comm] at hx
    exact (mul_neg_of_pos_of_neg (pow_pos hx' n) hy').not_gt hx
  · rintro ⟨n,hn,h⟩
    obtain ⟨g,hg,he⟩ := (vanish_iff hf).mpr hn
    rw [leading hg he,factorial_pos_iff] at h
    have hu : ∀ᶠ x in 𝓝 (0:ℝ), 0 < t * g x :=
      (continuousAt_const.mul hg.continuousAt).tendsto.eventually (lt_mem_nhds h)
    have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
    filter_upwards [hp,(he.and hu).filter_mono nhdsWithin_le_nhds] with x hx hy
    rw [hy.1,mul_left_comm]
    exact mul_pos (pow_pos hx n) hy.2

end Plane.Foliate.Sign
