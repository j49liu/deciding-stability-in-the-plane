import Plane.Smooth

/-! # Two-sided existence via the logarithmic radius
The patching proof of Scalar.PhaseBasic works with local Lipschitz
bounds by compactness of closed balls and finite solution arcs.
-/
noncomputable section
namespace Plane.Radial
open Set Metric Filter Topology
open scoped NNReal

theorem bounded_global
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (f : E → E) {L : ℝ≥0} (hf : LocallyLipschitz f)
    (hL : ∀ x, ‖f x‖ ≤ L) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ IsIntegralCurve γ (fun _ ↦ f) := by
  have hlocal : ∀ a : ℝ, 0 < a → ∃ γ : ℝ → E, γ 0 = x₀ ∧
      ∀ t ∈ Icc (-a) a,
        HasDerivWithinAt γ (f (γ t)) (Icc (-a) a) t := by
    intro a ha
    let t₀ : Icc (-a) a := ⟨0, by constructor <;> linarith⟩
    let A : ℝ≥0 := L * ⟨a, ha.le⟩
    obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall x₀ A) hf.locallyLipschitzOn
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
    let S := localCurve a '' Icc (-a) a ∪ localCurve b '' Icc (-b) b
    have hh (r : ℝ) (hr : 0 < r) : IsCompact (localCurve r '' Icc (-r) r) :=
      isCompact_Icc.image_of_continuousOn fun t ht => (localCurve_deriv r hr t ht).continuousWithinAt
    have hc : IsCompact S := (hh a ha).union (hh b (ha.trans_le hab))
    obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hf.locallyLipschitzOn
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
        ⟨localCurve_deriv_open b (lt_of_lt_of_le ha hab) t htb, Or.inr ⟨t,Ioo_subset_Icc_self htb,rfl⟩⟩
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


theorem global {A : ℝ → ℝ} (h : ContDiff ℝ 1 A) {M : ℝ}
    (hb : ∀ s, 0 ≤ s → ‖A s‖ ≤ M) (z : ℂ) :
    ∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => field A) := by
  let B (v : ℝ) := A ((Real.exp v * ‖z‖)^2)
  have hh : ContDiff ℝ 1 B := h.comp ((Real.contDiff_exp.mul contDiff_const).pow 2)
  obtain ⟨v,hv,hd⟩ := bounded_global B (L := M.toNNReal) hh.locallyLipschitz
    (fun x => (hb _ (sq_nonneg _)).trans (Real.le_coe_toNNReal _)) 0
  let X (t : ℝ) := (Real.exp (v t) : ℂ) * Complex.exp (t*Complex.I) * z
  have hx (t : ℝ) : ‖X t‖ = Real.exp (v t) * ‖z‖ := by
    simp [X,Complex.norm_exp_ofReal_mul_I]
  refine ⟨X,by simp [X,hv],fun t => ?_⟩
  have hr : HasDerivAt v (B (v t)) t := hd t
  have ht := (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).cexp
  have hd' := ((hr.exp.ofReal_comp).mul ht).mul_const z
  convert! hd' using 1
  simp only [field,hx,B,Complex.ofReal_mul,Complex.ofReal_one,id_eq]
  unfold X
  ring

end Plane.Radial

namespace Plane.Interpolation
open Plane.Radial Set
variable {R : ℕ → ℕ → Prop} (w : Schedule R) (e : ℕ)

theorem bounded_real : ∃ M : ℝ, 1 ≤ M ∧ ∀ s : ℝ, 0 ≤ s → ‖profile w e s‖ ≤ M := by
  obtain ⟨u,hu,h⟩ := damping w e
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 0) (b := u)).exists_bound_of_continuousOn
    (smooth w e (n := 1)).continuous.continuousOn
  refine ⟨max M 1,le_max_right _ _,fun s hs => ?_⟩
  by_cases hb : s ≤ u
  · exact (hM _ ⟨hs,hb⟩).trans (le_max_left _ _)
  have hi := h (s+1) (by linarith) (s:ℂ) (by norm_num)
  rw [← extends_real,Complex.norm_real] at hi
  apply hi.trans
  apply le_trans _ (le_max_right _ _)
  rw [Gevrey.damping,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le

theorem complete_circle (z : ℂ) :
    ∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => vector w e) := by
  obtain ⟨M,_,h⟩ := bounded_real w e
  exact Radial.global (A := -profile w e) (smooth w e).neg
    (M := M) (fun s hs => by simpa using h s hs) z

theorem complete_smooth (z : ℂ) :
    (∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => field (Punctured.flat w e))) ∧
    (∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => field (-Punctured.flat w e))) := by
  obtain ⟨M,hM,h⟩ := bounded_real w e
  have hb (s : ℝ) (_ : 0 ≤ s) : ‖Punctured.flat w e s‖ ≤ M := by
    unfold Punctured.flat
    split
    · rw [norm_zero]; linarith
    · exact h _ (sq_nonneg _)
  exact ⟨Radial.global (Punctured.c1 w e) hb z,
    Radial.global (A := -Punctured.flat w e) (Punctured.c1 w e).neg
      (M := M) (fun s hs => by simpa using hb s hs) z⟩

end Plane.Interpolation
