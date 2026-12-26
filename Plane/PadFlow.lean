import Plane.Orbit

/-! # Adding linear contracting coordinates to any autonomous equation -/
noncomputable section
namespace Plane.Pad
open Filter Topology
open scoped ContDiff

abbrev Extra (n : ℕ) := Fin n → ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}

def field (n : ℕ) (F : E → E) (x : E × Extra n) : E × Extra n :=
  (F x.1, (-10 : ℝ) • x.2)

variable {n : ℕ}

def decay (w : Extra n) (t : ℝ) := Real.exp (-10 * t) • w

@[simp] theorem decay_zero (w : Extra n) : decay w 0 = w := by simp [decay]

theorem decay_deriv (w : Extra n) (t : ℝ) :
    HasDerivAt (decay w) ((-10 : ℝ) • decay w t) t := by
  unfold decay
  simpa only [mul_one,smul_smul,mul_comm (Real.exp _)] using!
    (((hasDerivAt_id' t).const_mul (-10 : ℝ)).exp.smul_const w)

theorem decay_small (w : Extra n) {t : ℝ} (ht : 0 ≤ t) : ‖decay w t‖ ≤ ‖w‖ := by
  rw [decay,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))

theorem decay_limit (w : Extra n) : Tendsto (decay w) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (show (0:ℝ) < 10 by norm_num))
  unfold decay
  simpa only [neg_mul,Function.comp_def,id_eq,zero_smul] using!
    h.smul (tendsto_const_nhds (x := w))

theorem decay_unique {w : Extra n} {γ : ℝ → Extra n}
    (h : ODE.Solves (fun u => (-10 : ℝ) • u) w γ) {t : ℝ} (ht : 0 ≤ t) :
    γ t = decay w t := by
  have hl : ContDiff ℝ 1 (fun u : Extra n => (-10 : ℝ) • u) :=
    contDiff_id.const_smul (-10 : ℝ)
  exact h.unique ⟨decay_zero w,fun u _ => (decay_deriv w u).hasDerivWithinAt⟩
    hl.locallyLipschitz ht

theorem project {x : E × Extra n} {γ : ℝ → E × Extra n}
    (h : ODE.Solves (field n F) x γ) :
    ODE.Solves F x.1 (Prod.fst ∘ γ) ∧
      ∀ t, 0 ≤ t → (γ t).2 = decay x.2 t := by
  refine ⟨⟨congrArg Prod.fst h.1,fun t ht =>
    hasFDerivAt_fst.comp_hasDerivWithinAt t (h.2 t ht)⟩,fun t ht => ?_⟩
  exact decay_unique (γ := Prod.snd ∘ γ)
    ⟨congrArg Prod.snd h.1,fun s hs => hasFDerivAt_snd.comp_hasDerivWithinAt s (h.2 s hs)⟩ ht

theorem lift {x : E} {γ : ℝ → E} (h : ODE.Solves F x γ) (w : Extra n) :
    ODE.Solves (field n F) (x,w) (fun t => (γ t,decay w t)) :=
  ⟨Prod.ext h.1 (decay_zero w),fun t ht => (h.2 t ht).prodMk (decay_deriv w t).hasDerivWithinAt⟩

theorem complete (n : ℕ) (h : ∀ x, ∃ γ, γ 0 = x ∧ IsIntegralCurve γ (fun _ => F))
    (x : E × Extra n) :
    ∃ γ, γ 0 = x ∧ IsIntegralCurve γ (fun _ => field n F) := by
  obtain ⟨γ,h₀,hγ⟩ := h x.1
  exact ⟨fun t => (γ t,decay x.2 t),Prod.ext h₀ (decay_zero _),
    fun t => (hγ t).prodMk (decay_deriv _ t)⟩

omit [NormedSpace ℝ E] in
theorem sole (n : ℕ) (h : ∀ z, F z = 0 ↔ z = 0) (x : E × Extra n) :
    field n F x = 0 ↔ x = 0 := by
  rw [Prod.ext_iff,Prod.ext_iff (x := x)]
  simp [field,h]

theorem jacobian (n : ℕ)
    (h : HasFDerivAt F ((-10 : ℝ) • ContinuousLinearMap.id ℝ E) 0) :
    HasFDerivAt (field n F) ((-10 : ℝ) • ContinuousLinearMap.id ℝ (E × Extra n)) 0 := by
  have ht : HasFDerivAt (F ∘ Prod.fst)
      (((-10 : ℝ) • ContinuousLinearMap.id ℝ E).comp
        (ContinuousLinearMap.fst ℝ E (Extra n))) 0 := h.comp (f := Prod.fst) (0 : E × Extra n) hasFDerivAt_fst
  exact ht.prodMk (hasFDerivAt_snd.const_smul (-10 : ℝ))

theorem smooth (n : ℕ) (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (field n F) :=
  (h.comp contDiff_fst).prodMk (contDiff_snd.const_smul (-10 : ℝ))

theorem periodic (n : ℕ)
    (h : ∀ (γ : ℝ → E) (T : ℝ), 0 < T → Function.Periodic γ T →
      IsIntegralCurve γ (fun _ => F) → ∀ t, γ t = 0)
    (γ : ℝ → E × Extra n) (T : ℝ) (hT : 0 < T) (hp : Function.Periodic γ T)
    (hγ : IsIntegralCurve γ (fun _ => field n F)) (t : ℝ) : γ t = 0 := by
  apply Prod.ext
  · exact h (Prod.fst ∘ γ) T hT (fun s => congrArg Prod.fst (hp s))
      (fun s => hasFDerivAt_fst.comp_hasDerivAt _ (hγ s)) t
  have hu : ODE.Solves (field n F) (γ t) (fun s => γ (s+t)) :=
    ⟨by simp,fun s _ => ((hγ (s+t)).comp_add_const s t).hasDerivWithinAt⟩
  have he := (project hu).2 T hT.le
  rw [add_comm T t,hp t] at he
  change (γ t).2 = 0
  by_contra hn
  have ht : ‖decay (γ t).2 T‖ < ‖(γ t).2‖ := by
    rw [decay,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) (Real.exp_lt_one_iff.mpr (by linarith))
  exact (ne_of_lt ht) (congrArg norm he.symm)

end Plane.Pad
