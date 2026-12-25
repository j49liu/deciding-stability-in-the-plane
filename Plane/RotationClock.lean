import Plane.RotationPolar

/-! # Angular time of actual nonzero trajectories -/

noncomputable section
namespace Plane.Return.Rotation
open Filter Set Topology Metric Real
open Plane.Cutoff (spin spin_norm)

lemma angle_iso {g v : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (v t) t)
    (hb : ∀ t, v t ∈ Icc (1/2:ℝ) 2) (hz : g 0 = 0) :
    ∃ θ : ℝ ≃o ℝ, (∀ t, θ t = g t) ∧ θ.symm (2*π) ∈ Icc π (4*π) := by
  have hm : StrictMono g := strictMono_of_deriv_pos (fun t => by
    rw [(hg t).deriv]; linarith [(hb t).1])
  have h₁ : Monotone (fun t => g t - t/2) := by
    refine monotone_of_hasDerivAt_nonneg
      (fun t => (hg t).fun_sub ((hasDerivAt_id' t).div_const 2)) ?_
    intro t
    exact sub_nonneg.mpr (hb t).1
  have h₂ : Monotone (fun t => 2*t-g t) := by
    refine monotone_of_hasDerivAt_nonneg
      (fun t => ((hasDerivAt_id' t).const_mul 2).fun_sub (hg t)) ?_
    intro t
    simp [(hb t).2]
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hs : Function.Surjective g := by
    intro r
    have ha := h₁ (show -2*|r| ≤ 0 by nlinarith [abs_nonneg r])
    have hb' := h₁ (show (0:ℝ) ≤ 2*|r| by positivity)
    exact intermediate_value_univ (-2*|r|) (2*|r|) hc
      ⟨by linarith [neg_abs_le r],by linarith [le_abs_self r]⟩
  let θ := StrictMono.orderIsoOfSurjective g hm hs
  refine ⟨θ,fun _ => rfl,?_⟩
  have hx := h₂ pi_pos.le
  have hy := h₁ (show 0 ≤ 4*π by positivity)
  rw [mem_Icc,← θ.le_iff_le,← θ.le_iff_le (x := θ.symm (2*π)),θ.apply_symm_apply]
  change g π ≤ 2*π ∧ 2*π ≤ g (4*π)
  constructor <;> linarith

structure LogArc (F : ℂ → ℂ) (X : ℝ → ℂ) (z : ℂ) where
  l : ℝ → ℝ
  θ : ℝ ≃o ℝ
  start : θ 0 = 0
  bounds : θ.symm (2*π) ∈ Icc π (4*π)
  shape : ∀ t ∈ Icc 0 (4*π), X t = spin (exp (l t)) (θ t) * z
  radial : ∀ t ∈ Icc 0 (4*π), HasDerivAt l (F (X t) / X t).re t
  angular : ∀ t ∈ Icc 0 (4*π), HasDerivAt θ (F (X t) / X t).im t
  pos : ∀ t ∈ Icc 0 (4*π), 0 < (F (X t) / X t).im

variable {F : ℂ → ℂ} {X : ℝ → ℂ} {z : ℂ}

theorem log_arc (hf : Continuous F) (hx : X 0 = z)
    (hd : ∀ t ∈ Icc 0 (4*π), HasDerivAt X (F (X t)) t)
    (hn : ∀ t ∈ Icc 0 (4*π), X t ≠ 0)
    (hb : ∀ t ∈ Icc 0 (4*π), (F (X t) / X t).im ∈ Icc (1/2:ℝ) 2) :
    Nonempty (LogArc F X z) := by
  have ht : 0 < 4*π := by positivity
  let c (s : ℝ) := min (4*π) (max 0 s)
  have hc (s : ℝ) : c s ∈ Icc 0 (4*π) :=
    ⟨le_min ht.le (le_max_left ..),min_le_left ..⟩
  let q (s : ℝ) := F (X (c s)) / X (c s)
  have hX : ContinuousOn X (Icc 0 (4*π)) := fun t h => (hd t h).continuousAt.continuousWithinAt
  have hq : Continuous q :=
    ((hf.comp (hX.comp_continuous (by unfold c; fun_prop) hc))).div
      (hX.comp_continuous (by unfold c; fun_prop) hc) (fun t => hn _ (hc t))
  let L (s : ℝ) := ∫ u in (0:ℝ)..s, q u
  have hL (s : ℝ) : HasDerivAt L (q s) s :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
  have hL0 : L 0 = 0 := by simp [L]
  have hθ (t : ℝ) : HasDerivAt (fun s => (L s).im) (q t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hL t)
  obtain ⟨θ,hθ',hθb⟩ := angle_iso hθ (fun s => hb _ (hc s)) (by simp [hL0])
  have hq' (t : ℝ) (h : t ∈ Icc 0 (4*π)) : q t = F (X t) / X t :=
    by simp [q,c,max_eq_right h.1,min_eq_right h.2]
  refine ⟨⟨fun t => (L t).re,θ,by simp [hθ',hL0],hθb,?_,?_,?_,?_⟩⟩
  · let Y (t : ℝ) := X t * Complex.exp (-L t)
    have hY (t : ℝ) (h : t ∈ Icc 0 (4*π)) : HasDerivAt Y 0 t := by
      convert! (hd _ h).fun_mul (hL t).neg.cexp using 1
      rw [hq' _ h]
      field_simp [hn t h]
      ring
    intro t h
    have he : Y t = Y 0 := (convex_Icc _ _).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hY s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hY s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc ht s hs)]
        simp) h (left_mem_Icc.mpr ht.le)
    simp only [Y,Complex.exp_neg,hL0,hx,Complex.exp_zero,inv_one,mul_one] at he
    rw [hθ',spin,Complex.ofReal_exp,← Complex.exp_add,Complex.re_add_im]
    rw [← he]
    field_simp
  · intro t h
    rw [← hq' t h]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hL t)
  · intro t h
    rw [← hq' t h,show (θ : ℝ → ℝ) = fun s => (L s).im from funext hθ']
    exact hθ t
  · intro t h
    linarith [(hb _ h).1]

end Plane.Return.Rotation
