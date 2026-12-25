import Plane.ChordBounds

/-! # Turning angles of the three secants -/
noncomputable section
namespace Plane.Transverse
open Set Real Filter Topology

variable {γ : ℝ → ℂ} {a b x y z : ℝ}

def Lift.W (l : Lift γ) (s t u : ℝ) : ℂ :=
  l.L (s,t) + l.L (t,u) - l.L (s,u)

theorem Lift.Wexp (l : Lift γ) (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) :
    Complex.exp (l.W x y z) * (γ x - γ z) = (γ x - γ y) * (γ y - γ z) := by
  have e (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) :
      Complex.exp (l.L (s,t)) = γ s - γ t := l.chord (s,t) ⟨hs,hst⟩
  rw [W,Complex.exp_sub,Complex.exp_add,← e x z hx (hxy.trans hyz),
    div_mul_cancel₀ _ (Complex.exp_ne_zero _),e x y hx hxy,e y z (hx.trans hxy.le) hyz]

theorem real_at (h : x ∈ crossings γ a b) : γ x = ((γ x).re : ℂ) :=
  Complex.ext rfl h.2.1

theorem gap {t : ℝ} (ht : 0 ≤ t) (h : t ∉ crossings γ a b)
    (hx : x ∈ crossings γ a b) (hy : y ∈ crossings γ a b) (he : (γ t).im = 0) :
    0 < ((γ t).re - (γ y).re)*((γ t).re - (γ x).re) := by
  rcases le_or_gt (γ t).re a with hl|hl
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hl.trans_lt hy.2.2.1))
      (sub_neg.mpr (hl.trans_lt hx.2.2.1))
  have hr := le_of_not_gt fun hh => h ⟨ht,he,hl,hh⟩
  exact mul_pos (sub_pos.mpr (hy.2.2.2.trans_le hr)) (sub_pos.mpr (hx.2.2.2.trans_le hr))

theorem Lift.leftRatio (l : Lift γ) (hx : 0 ≤ x)
    (hy : y ∈ crossings γ a b) (hz : z ∈ crossings γ a b) (hyz : y < z)
    (hg : ∀ t ∈ Ioo x y, t ∉ crossings γ a b) (hle : (γ z).re < (γ y).re) :
    ∀ s ∈ Ioo x y, Ratio (l.W s y z) (γ s) (γ z).re (γ y).re := by
  intro s hs
  have H := gap (hx.trans hs.1.le) (hg s hs) hz hy
  refine ⟨hle.ne',fun h => ?_,H,?_⟩
  · have hd := H (by rw [h]; simp)
    simp [h] at hd
  · rw [← real_at hz,← real_at hy]
    exact l.Wexp (hx.trans hs.1.le) hs.2 hyz

theorem Lift.rightRatio (l : Lift γ) (hx : x ∈ crossings γ a b)
    (hy : y ∈ crossings γ a b) (hxy : x < y)
    (hg : ∀ t ∈ Ioo y z, t ∉ crossings γ a b) (hle : (γ x).re < (γ y).re) :
    ∀ t ∈ Ioo y z, Ratio (l.W x y t) (-γ t) (-(γ x).re) (-(γ y).re) := by
  intro t ht
  have H := gap (hy.1.trans ht.1.le) (hg t ht) hx hy
  refine ⟨(neg_lt_neg hle).ne,fun h => ?_,fun he => ?_,?_⟩
  · rw [Complex.ofReal_neg,neg_inj] at h
    have hd := H (by rw [h]; simp)
    simp [h] at hd
  · simp only [Complex.neg_im,neg_eq_zero] at he
    simp only [Complex.neg_re]
    convert H he using 1
    ring
  · rw [Complex.ofReal_neg,Complex.ofReal_neg,← real_at hx,← real_at hy]
    linear_combination l.Wexp hx.1 hxy ht.1

end Plane.Transverse
