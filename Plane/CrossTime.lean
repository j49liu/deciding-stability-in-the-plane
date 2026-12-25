import Plane.CrossRadial

/-! # Completeness via a bounded equation for logarithmic radius

We adapt the interval patching in Scalar.PhaseBasic to local Lipschitz
bounds on compact sets.
-/
noncomputable section
namespace Plane.Cross
open Plane.Radial Plane.ODE Filter Set Topology
open scoped NNReal
private theorem globalCurve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    (f : E → E) {L : ℝ≥0} (hlip : LocallyLipschitz f)
    (hL : ∀ x, ‖f x‖ ≤ L) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ IsIntegralCurve γ (fun _ ↦ f) := by
  have hlocal : ∀ a : ℝ, 0 < a → ∃ γ : ℝ → E, γ 0 = x₀ ∧
      ∀ t ∈ Icc (-a) a,
        HasDerivWithinAt γ (f (γ t)) (Icc (-a) a) t := by
    intro a ha
    let t₀ : Icc (-a) a := ⟨0, by constructor <;> linarith⟩
    let A : ℝ≥0 := L * ⟨a, ha.le⟩
    obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall x₀ A) hlip.locallyLipschitzOn
    have hPL : IsPicardLindelof (fun _ ↦ f) t₀ x₀ A 0 L K := by
      apply IsPicardLindelof.of_time_independent
      · intro x hx
        exact hL x
      · exact hK
      · change (L : ℝ) * max (a - 0) (0 - -a) ≤ (A : ℝ) - 0
        simp only [sub_zero, zero_sub, neg_neg, max_self]
        rfl
    simpa [t₀] using hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let localCurve : ℝ → ℝ → E := fun a ↦
    if ha : 0 < a then Classical.choose (hlocal a ha) else fun _ ↦ x₀
  have localCurve_zero (a : ℝ) (ha : 0 < a) : localCurve a 0 = x₀ := by
    simp only [localCurve, dite_eq_left ha]
    exact (Classical.choose_spec (hlocal a ha)).1
  have localCurve_deriv (a : ℝ) (ha : 0 < a) :
      ∀ t ∈ Icc (-a) a,
        HasDerivWithinAt (localCurve a) (f (localCurve a t))
          (Icc (-a) a) t := by
    simp only [localCurve, dite_eq_left ha]
    exact (Classical.choose_spec (hlocal a ha)).2
  have localCurve_deriv_open (a : ℝ) (ha : 0 < a) :
      ∀ t ∈ Ioo (-a) a,
        HasDerivAt (localCurve a) (f (localCurve a t)) t := by
    intro t ht
    exact (localCurve_deriv a ha t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have localCurve_compatible {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      EqOn (localCurve a) (localCurve b) (Ioo (-a) a) := by
    let S := localCurve a '' Icc (-a) a ∪ localCurve b '' Icc (-a) a
    have hg : IsIntegralCurveOn (localCurve a) (fun _ => f) (Icc (-a) a) :=
      localCurve_deriv a ha
    have hb := ha.trans_le hab
    have hj : IsIntegralCurveOn (localCurve b) (fun _ => f) (Icc (-b) b) :=
      localCurve_deriv b hb
    have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hg.continuousOn).union
      (isCompact_Icc.image_of_continuousOn (hj.continuousOn.mono
        (Icc_subset_Icc (neg_le_neg hab) hab)))
    obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
      hlip.locallyLipschitzOn
    apply ODE_solution_unique_of_mem_Ioo
      (v := fun _ ↦ f) (s := fun _ ↦ S)
      (K := K) (t₀ := 0)
    · intro t ht
      exact hK
    · exact ⟨by linarith, ha⟩
    · intro t ht
      exact ⟨localCurve_deriv_open a ha t ht, Or.inl ⟨t,Ioo_subset_Icc_self ht,rfl⟩⟩
    · intro t ht
      have htb : t ∈ Ioo (-b) b :=
        ⟨lt_of_le_of_lt (neg_le_neg hab) ht.1, lt_of_lt_of_le ht.2 hab⟩
      exact
        ⟨localCurve_deriv_open b (lt_of_lt_of_le ha hab) t htb, Or.inr ⟨t,Ioo_subset_Icc_self ht,rfl⟩⟩
    · rw [localCurve_zero a ha,
        localCurve_zero b (lt_of_lt_of_le ha hab)]
  let γ : ℝ → E := fun t ↦ localCurve (|t| + 1) t
  refine ⟨γ, by simp [γ, localCurve_zero], ?_⟩
  intro t
  let a : ℝ := |t| + 1
  have ha : 0 < a := by positivity
  have ht : t ∈ Ioo (-a) a := by
    rw [mem_Ioo, ← abs_lt]
    exact lt_add_one |t|
  have heq : γ =ᶠ[𝓝 t] localCurve a := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Ioo (-a) a, Ioo_mem_nhds ht.1 ht.2, ?_⟩
    intro s hs
    change localCurve (|s| + 1) s = localCurve a s
    by_cases hle : |s| + 1 ≤ a
    · exact localCurve_compatible (by positivity) hle
        (by rw [mem_Ioo, ← abs_lt]; exact lt_add_one |s|)
    · exact (localCurve_compatible ha (le_of_not_ge hle)
        (by simpa [abs_lt] using hs)).symm
  exact (localCurve_deriv_open a ha t ht).congr_of_eventuallyEq heq


def Bounded (A : ℝ → ℝ) : Prop := ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |A x| ≤ C

variable {A : ℝ → ℝ}

theorem log_radius (hs : ContDiff ℝ 1 A) (hb : Bounded A) {x : ℝ} (hx : 0 < x) :
    ∃ γ : ℝ → ℝ, γ 0 = x ∧ (∀ t, 0 < γ t) ∧
      ∀ t, HasDerivAt γ (line A (γ t)) t := by
  obtain ⟨C,hC⟩ := hb
  let g (u : ℝ) := A ((Real.exp u)^2)
  have hl : ContDiff ℝ 1 g := by unfold g; fun_prop
  have hd (u : ℝ) : ‖g u‖ ≤ (Real.toNNReal C : ℝ) := by
    rw [Real.norm_eq_abs]
    exact (hC _ (sq_nonneg _)).trans (Real.le_coe_toNNReal C)
  obtain ⟨γ,hγ,h⟩ := globalCurve g hl.locallyLipschitz hd (Real.log x)
  refine ⟨fun t => Real.exp (γ t),by simp [hγ,Real.exp_log hx],fun _ => Real.exp_pos _,fun t => ?_⟩
  simpa only [line,g,mul_comm] using (h t).exp

theorem complete (hs : ContDiff ℝ 1 A) (hb : Bounded A) (z : ℂ) :
    ∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => field A) := by
  by_cases hz : z = 0
  · exact ⟨fun _ => 0,hz.symm,isIntegralCurve_const (by simp [field])⟩
  obtain ⟨u,hu,he⟩ := direction z
  obtain ⟨γ,h₀,_,hγ⟩ := log_radius hs hb (norm_pos_iff.mpr hz)
  refine ⟨spin u γ,by simp [spin,h₀,he],fun t => ?_⟩
  have hd := (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).cexp
  have hl := (((hγ t).ofReal_comp).mul hd).mul_const u
  convert! hl using 1
  simp only [field,norm_spin hu,sq_abs,line,Complex.ofReal_mul,Complex.ofReal_one,id_eq]
  unfold spin
  ring

end Plane.Cross
