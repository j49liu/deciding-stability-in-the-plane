import Plane.ScoreInvariant

/-! # Convergence on bounded trajectories -/
noncomputable section
namespace Plane.Escape
open Real Set Filter Topology

theorem anti_ray {f g : ℝ → ℝ} {a : ℝ}
    (hd : ∀ t, a ≤ t → HasDerivWithinAt f (g t) (Ici a) t)
    (hn : ∀ t, a ≤ t → g t ≤ 0) : AntitoneOn f (Ici a) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => hn t (interior_subset ht))

theorem anti_limit {f : ℝ → ℝ} {a b : ℝ} (ha : AntitoneOn f (Ici a))
    (hb : ∀ t, a ≤ t → b ≤ f t) :
    ∃ L, b ≤ L ∧ Tendsto f atTop (𝓝 L) ∧ ∀ t, a ≤ t → L ≤ f t := by
  let F (s : ℝ) := f (max a s)
  have h : Antitone F := fun s t hst => ha (mem_Ici.mpr (le_max_left a s))
    (mem_Ici.mpr (le_max_left a t)) (max_le_max le_rfl hst)
  have hl : BddBelow (Set.range F) := ⟨b, by rintro _ ⟨s,rfl⟩; exact hb _ (le_max_left _ _)⟩
  refine ⟨iInf F,le_ciInf (fun t => hb _ (le_max_left _ _)),
    (tendsto_atTop_ciInf h hl).congr' ?_, fun t ht => ?_⟩
  · exact (eventually_ge_atTop a).mono (fun t ht => by simp [F,max_eq_right ht])
  · simpa only [F,max_eq_right ht] using ciInf_le hl t

theorem decay {f g : ℝ → ℝ} {a c : ℝ} (hc : 0 < c)
    (hn : ∀ t, 0 ≤ f t) (hd : ∀ t, a ≤ t → HasDerivWithinAt f (g t) (Ici a) t)
    (hb : ∀ t, a ≤ t → g t ≤ -(c * f t)) : Tendsto f atTop (𝓝 0) := by
  have ha := anti_ray hd (fun t ht => (hb t ht).trans (neg_nonpos.mpr (mul_nonneg hc.le (hn t))))
  obtain ⟨L,hL,ht,hle⟩ := anti_limit ha (fun t _ => hn t)
  rcases hL.eq_or_lt with h|h
  · rwa [h]
  have he (t : ℝ) (ht : a ≤ t) : HasDerivWithinAt (fun s => f s + c*L*s)
      (g t + c*L) (Ici a) t := by
    convert! (hd t ht).add ((hasDerivAt_id' t).hasDerivWithinAt.const_mul (c*L)) using 1
    simp
  have ham := anti_ray he (fun t ht => by
    linarith [hb t ht, mul_le_mul_of_nonneg_left (hle t ht) hc.le])
  obtain ⟨T,hT⟩ := exists_gt (max a ((f a + c*L*a)/(c*L)))
  rw [max_lt_iff] at hT
  have hii := ham (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT.1.le) hT.1.le
  linarith [(div_lt_iff₀ (by positivity : 0 < c*L)).mp hT.2,hn T]

theorem brake_lower (M : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc (0 : ℝ) R, c ≤ brake s^M := by
  have h : Continuous (fun s => brake s^M) := by unfold brake; fun_prop
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hR) h.continuousOn
  exact ⟨_,pow_pos (brake_pos s) M,fun _ ht => hs ht⟩

theorem rate_y_bound {h : ℝ} (hh : 0 ≤ h) (M : ℕ) (x y : ℝ) :
    rate M h x y 1 ≤ -(brake (x^2+y^2)^M) := by
  have hb := pow_pos (brake_pos (x^2+y^2)) M
  rw [rate_y,neg_mul,mul_neg,neg_le_neg_iff]
  have h₁ : 1 ≤ 1+h := by linarith
  have h₂ : 1 ≤ (1+x^2)*sin y^2+1 := le_add_of_nonneg_left (by positivity)
  exact le_mul_of_one_le_right hb.le (one_le_mul_of_one_le_of_one_le h₁ h₂)

theorem rate_x_bound {h x y : ℝ} (hh : 0 ≤ h) (M : ℕ) (ha : A h x y ≤ 0) :
    rate M h x y 0 ≤ -(brake (x^2+y^2)^M) := by
  have hb := pow_pos (brake_pos (x^2+y^2)) M
  have hk := factor_pos M hh x y
  have hf : brake (x^2+y^2)^M ≤ factor M h x y :=
    le_mul_of_one_le_right hb.le (one_le_mul_of_one_le_of_one_le (by linarith) (by nlinarith))
  have ht : (1+y^2)*(-1+x^2*A h x y) ≤ -1 := by
    have h₁ : -1+x^2*A h x y ≤ -1 := add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) ha)
    linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+y^2 by positivity),sq_nonneg y]
  simp only [rate,Matrix.cons_val_zero]
  linarith [mul_le_mul_of_nonneg_left ht hk.le]

namespace Path
variable {H : Formula} {U : ℕ → ℕ → Prop} {e M : ℕ} {x y : ℝ → ℝ}
    (p : Path M H e x y) (h : BandScore U H)

def rs (M : ℕ) (H : Formula) (e : ℕ) (x y : ℝ → ℝ) (t : ℝ) :=
  rate M (H e (x t) (y t)) (x t) (y t)

include p

theorem dx (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => x s ^ 2) (2*rs M H e x y t 0 * x t ^ 2) (Ici 0) t := by
  convert (p t ht).1.pow 2 using 1
  norm_num [field,rs]
  ring

theorem dy (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => y s ^ 2) (2*rs M H e x y t 1 * y t ^ 2) (Ici 0) t := by
  convert (p t ht).2.pow 2 using 1
  norm_num [field,rs]
  ring

include h
theorem anti_y : AntitoneOn (fun t => y t ^ 2) (Ici 0) :=
  anti_ray p.dy (fun t _ => mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (rate_y_neg M (h.nonneg _ _ _) _ _).le)
    (sq_nonneg _))

theorem anti_x {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ t, a ≤ t → A (H e (x t) (y t)) (x t) (y t) ≤ 0) :
    AntitoneOn (fun t => x t ^ 2) (Ici a) :=
  anti_ray (fun t ht => (p.dx t (ha.trans ht)).mono (Ici_subset_Ici.mpr ha)) (fun t ht =>
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (rate_x_neg_of_A M (h.nonneg _ _ _) (hb t ht)).le) (sq_nonneg _))


theorem bounded_y {a R : ℝ} (ha : 0 ≤ a) (hb : ∀ t, a ≤ t → x t ^ 2 ≤ R) :
    Tendsto (fun t => y t ^ 2) atTop (𝓝 0) := by
  have hr : 0 ≤ R := (sq_nonneg _).trans (hb a le_rfl)
  obtain ⟨c,hc,hmin⟩ := brake_lower M (show 0 ≤ R + y 0 ^ 2 by positivity)
  refine decay (mul_pos zero_lt_two hc) (fun _ => sq_nonneg _)
    (fun t ht => (p.dy t (ha.trans ht)).mono (Ici_subset_Ici.mpr ha)) ?_
  intro t ht
  have ht' := ha.trans ht
  have hy : y t ^ 2 ≤ y 0 ^ 2 := p.anti_y h (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht') ht'
  have hm := hmin (x t^2+y t^2) ⟨by positivity,add_le_add (hb t ht) hy⟩
  have hd : rs M H e x y t 1 ≤ -c :=
    (rate_y_bound (h.nonneg _ _ _) M _ _).trans (neg_le_neg hm)
  linarith [mul_le_mul_of_nonneg_right hd (sq_nonneg (y t))]

theorem small_y (hy : Tendsto (fun t => y t ^ 2) atTop (𝓝 0)) :
    Tendsto (fun t => x t ^ 2) atTop (𝓝 0) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
    (hy.eventually (gt_mem_nhds zero_lt_one)))
  have ha₀ := (ha a le_rfl).1
  have hb (t : ℝ) (ht : a ≤ t) : A (H e (x t) (y t)) (x t) (y t) ≤ 0 :=
    (A_neg_of_low_height (h.nonneg _ _ _) (abs_le_of_sq_le_sq
      (by simpa using (ha t ht).2.le) zero_le_one) _).le
  obtain ⟨c,hc,hmin⟩ := brake_lower M (show 0 ≤ x a ^ 2 + 1 by positivity)
  refine decay (mul_pos zero_lt_two hc) (fun _ => sq_nonneg _)
    (fun t ht => (p.dx t (ha₀.trans ht)).mono (Ici_subset_Ici.mpr ha₀)) ?_
  intro t ht
  have hx : x t ^ 2 ≤ x a ^ 2 := p.anti_x h ha₀ hb (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hm := hmin (x t^2+y t^2) ⟨by positivity,add_le_add hx (ha t ht).2.le⟩
  have hd : rs M H e x y t 0 ≤ -c :=
    (rate_x_bound (h.nonneg _ _ _) M (hb t ht)).trans (neg_le_neg hm)
  linarith [mul_le_mul_of_nonneg_right hd (sq_nonneg (x t))]

omit h in
theorem x_barrier {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hx : x a ^ 2 ≤ R^2)
    (hr : ∀ s, a ≤ s → |x s| = R → rs M H e x y s 0 < 0) :
    ∀ t, a ≤ t → x t ^ 2 ≤ R^2 := by
  intro t ht
  have hh := image_le_of_deriv_right_lt_deriv_boundary
    ((p.cx.pow 2).mono (show Icc a t ⊆ Ici 0 from fun _ hu => ha.trans hu.1))
    (fun u hu => (p.dx u (ha.trans hu.1)).mono (Ici_subset_Ici.mpr (ha.trans hu.1)))
    hx (fun u => hasDerivAt_const u (R^2))
    (fun s hs heq => by
      change x s ^ 2 = R^2 at heq
      have ha' : |x s| = R := by rw [← Real.sqrt_sq_eq_abs,heq,Real.sqrt_sq hR.le]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg zero_lt_two (hr s hs.1 ha'))
        (by rw [heq]; positivity))
  exact hh (right_mem_Icc.mpr ht)

theorem small_strip {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hl : R ≤ 1/2)
    (hx : |x a| ≤ R) : ∀ t, a ≤ t → x t ^ 2 ≤ R^2 := by
  apply p.x_barrier ha hR (by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2)
  intro s _ heq
  exact rate_x_neg M (h.nonneg _ _ _) ((inward_strip (h.nonneg _ _ _)
    (heq.le.trans hl) _).trans_lt (by norm_num))

end Path
end Plane.Escape
