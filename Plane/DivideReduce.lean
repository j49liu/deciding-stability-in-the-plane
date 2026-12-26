import Mathlib

/-!
# A Euclidean step for two real analytic germs

A remainder of positive degree in the second coordinate may vanish on
the first-coordinate axis x = 0. Cancel a power of x before the next
division. On x = 0 the original divisor is already nonzero away from
the origin, so cancelling that power does not create missed zeros.
-/
noncomputable section
namespace Plane.Divide
open Filter Topology
abbrev Form := ℝ × ℝ → ℝ

def Regular (g : Form) (n : ℕ) :=
  ∃ u : ℝ → ℝ, AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧
    ∀ᶠ y in 𝓝 (0:ℝ), g (0,y) = y^n * u y

def Factored (f g : Form) :=
  ∃ h p q : Form, AnalyticAt ℝ h (0,0) ∧ AnalyticAt ℝ p (0,0) ∧ AnalyticAt ℝ q (0,0) ∧
    ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ),
      f z = h z * p z ∧ g z = h z * q z ∧ (p z = 0 → q z = 0 → z = (0,0))

variable {f g r u a : Form} {m n k : ℕ}

theorem Regular.order (h : Regular g m) (hg : AnalyticAt ℝ g (0,0)) :
    analyticOrderAt (fun t : ℝ => g (0,t)) 0 = m := by
  have ha : AnalyticAt ℝ (fun t : ℝ => g (0,t)) 0 :=
    hg.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨b,hb,h₀,he⟩ := h
  refine ha.analyticOrderAt_eq_natCast.mpr ⟨b,hb,h₀,?_⟩
  simpa only [sub_zero,smul_eq_mul] using he

theorem Regular.axis (h : Regular g m) :
    ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), z.1 = 0 → g z = 0 → z = (0,0) := by
  obtain ⟨b,hb,h₀,he⟩ := h
  have ht : Tendsto Prod.snd (𝓝 ((0,0) : ℝ × ℝ)) (𝓝 0) := continuousAt_snd.tendsto
  filter_upwards [ht.eventually he,ht.eventually (hb.continuousAt.eventually_ne h₀)]
    with z hz hb' h₁ h₂
  apply Prod.ext h₁
  by_contra hn
  rw [← h₁] at hz
  exact mul_ne_zero (pow_ne_zero m hn) hb' (hz.symm.trans h₂)

theorem Factored.step (h : Factored g r) (hg : Regular g m)
    (hu : AnalyticAt ℝ u (0,0)) (h₀ : u (0,0) ≠ 0) (ha : AnalyticAt ℝ a (0,0))
    (he : ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), f z = g z * a z + u z * (z.1^k * r z)) :
    Factored f g := by
  obtain ⟨w,p,q,hw,hp,hq,h⟩ := h
  refine ⟨w,fun z => p z * a z + u z * (z.1^k * q z),p,hw,
    (hp.mul ha).add (hu.mul ((analyticAt_fst.pow _).mul hq)),hp,?_⟩
  filter_upwards [h,he,hg.axis,hu.continuousAt.eventually_ne h₀] with z h₁ h₂ h₃ h₄
  refine ⟨by rw [h₂,h₁.1,h₁.2.1]; ring,h₁.1,?_⟩
  intro hb hc
  by_cases hz : z.1 = 0
  · exact h₃ hz (by rw [h₁.1,hc,mul_zero])
  rw [hc,zero_mul,zero_add] at hb
  exact h₁.2.2 hc ((mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left h₄)).resolve_left
    (pow_ne_zero k hz))

end Plane.Divide
