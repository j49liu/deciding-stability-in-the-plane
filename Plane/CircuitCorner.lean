import Plane.CircuitCornerHyper
import Plane.CircuitCornerRates
import Plane.CircuitInduction

/-! # Section labels at a singular corner of the resolution -/

noncomputable section
namespace Plane.Foliate.Circuit
open Euler.Net AlgebraicSeries Resolve Filter Topology
open BlowupJet (sign sign_ne second)
open Escape (coords)

variable {α : Type*} {C : Labels α} {A : Jet} {F : Pt → Pt}
  {i j : Bool} {p q : ℂ → ℝ}

private theorem opposite_axes (hf : Expansion A F) (ha : Alone F)
    (hx : Inv A false) (hy : Inv A true)
    (hs : AxisSign A true (sign i) (sign i) ↔ ¬AxisSign A false (sign j) (sign j)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (sign i * F (axis_point true (sign i*t)) 0) *
      (sign j * F (axis_point false (sign j*t)) 1) < 0 := by
  by_cases h : AxisSign A true (sign i) (sign i)
  · have h' := (axis_sign_neg hf ha hx (sign_ne _) (sign_ne _)).mp (hs.mp h)
    filter_upwards [(axis_sign_iff hf (sign_ne _) (sign_ne _)).mp h,
      (axis_sign_iff hf (sign_ne _) (neg_ne_zero.mpr (sign_ne _))).mp h'] with t ht ht'
    rw [neg_mul,neg_pos] at ht'
    exact mul_neg_of_pos_of_neg ht ht'
  have h' := (axis_sign_neg hf ha hy (sign_ne _) (sign_ne _)).mp h
  have hh := not_not.mp (mt hs.mpr h)
  filter_upwards [(axis_sign_iff hf (sign_ne _) (neg_ne_zero.mpr (sign_ne _))).mp h',
    (axis_sign_iff hf (sign_ne _) (sign_ne _)).mp hh] with t ht ht'
  rw [neg_mul,neg_pos] at ht
  exact mul_neg_of_neg_of_pos ht ht'

private theorem opposite_rates (hf : Expansion A F) (ha : Alone F)
    (hx : Inv A false) (hy : Inv A true)
    (hs : AxisSign A true (sign i) (sign i) ↔ ¬AxisSign A false (sign j) (sign j))
    (he : ∀ᶠ w in 𝓝 (0:ℂ), (backward F (-1) i j w).re = w.re * p w)
    (hv : ∀ᶠ w in 𝓝 (0:ℂ), (backward F (-1) i j w).im = w.im * q w) :
    Opposite p q := by
  have hr : Tendsto Complex.ofReal (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hi : Tendsto (fun t : ℝ => Complex.mk 0 t) (𝓝[>] 0) (𝓝 0) :=
    (BlowupLift.analytic_pair (x := fun _ : ℝ => 0) analyticAt_const analyticAt_id).continuousAt
      |>.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hr.eventually he,hi.eventually hv,opposite_axes hf ha hx hy hs] with t ht ht' ho
  have h₁ : coords (mirror i j t) = axis_point true (sign i*t) := by
    funext k
    fin_cases k <;> simp [axis_point,mirror]
  have h₂ : coords (mirror i j ⟨0,t⟩) = axis_point false (sign j*t) := by
    funext k
    fin_cases k <;> simp [axis_point,mirror]
  rw [backward_re_apply,h₁,neg_one_mul,mul_neg,neg_neg] at ht
  rw [backward_im_apply,h₂,neg_one_mul,mul_neg,neg_neg] at ht'
  rw [ht,ht'] at ho
  change t * p t * (t * q ⟨0,t⟩) < 0 at ho
  rw [mul_mul_mul_comm] at ho
  exact lt_of_not_ge fun h => ho.not_ge (mul_nonneg (mul_self_nonneg t) h)

private theorem reflection (F : Pt → Pt) (i j : Bool) :
    backward F (-1) i j = conjugate i j (complexify F) := by
  funext w
  apply Complex.ext <;> simp [backward,conjugate,mirror]

theorem cornerLaw (hh : HyperLaw C) (hw : WeakLaw C) : CornerLaw C := by
  intro A F L i j hf ha hx hy _ hd hs ht
  obtain ⟨p,hp,hp₀,he⟩ := backward_re hf hx (-1) i j
  obtain ⟨q,hq,hq₀,hv⟩ := backward_im hf hy (-1) i j
  have hn : p 0 ≠ 0 ∨ q 0 ≠ 0 := by simpa [hp₀,hq₀,Diagonal] using hd
  have ht' : Tracks (backward F (-1) i j) quadrant (L ∘ mirror i j) :=
    (reflection F i j).symm ▸ ht.reflect
  exact (compare_rates hh hw hp hq hn (opposite_rates hf ha hx hy hs he hv)
    (he.and hv) ht').reflect

theorem DampedLaw.corner (hd : DampedLaw C) (hc : Admissible C) (hw : WeakLaw C) :
    CornerLaw C := cornerLaw (hd.hyper hc) hw

end Plane.Foliate.Circuit
