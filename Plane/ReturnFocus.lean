import Plane.ReturnCases

/-!
# Smooth focus reduction, comparison on the actual turn

We use only the strict score gap on one interval. A uniform estimate
for the inverse squared radius supplies a short time interval where
the winning score stays above its threshold.
-/

noncomputable section
namespace Plane.Return.Focus
open Set Filter Topology Real

def amp (W : ℝ → ℝ) (u t : ℝ) := Real.exp (u * (W (u * cos (2*t)) - 4))
def drift (W L : ℝ → ℝ) (u t : ℝ) := 2*u*(amp W u t - amp L u t)

structure Turn (W L : ℝ → ℝ) (σ T : ℝ) (U : ℝ → ℝ) : Prop where
  sign : |σ| = 1
  start : U 0 = T
  equation : ∀ t ∈ Icc 0 (2*π), HasDerivAt U (σ * drift W L (U t) t) t

variable {W L U : ℝ → ℝ} {T σ δ : ℝ}

lemma drift_small (hW : ∀ x, W x ≤ 1) (hL : ∀ x, L x ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    |drift W L u t| ≤ 4*(u*Real.exp (-3*u)) := by
  have he (F : ℝ → ℝ) (h : ∀ x, F x ≤ 1) : |amp F u t| ≤ Real.exp (-3*u) := by
    rw [amp,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (h (u*cos (2*t))) hu]
  rw [drift,abs_mul,abs_of_nonneg (show 0 ≤ 2*u by positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (he W hW) (he L hL))) (by positivity : 0 ≤ 2*u)).trans_eq ?_
  ring

lemma decay {a : ℝ} (ha : 0 < a) :
    Tendsto (fun u : ℝ => u*Real.exp (-a*u)) atTop (𝓝 0) := by
  simpa only [Real.rpow_one,neg_mul] using
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) a ha

theorem close (hW : ∀ x, W x ≤ 1) (hL : ∀ x, L x ≤ 1) (hd : 0 < δ) :
    ∀ᶠ T in atTop, ∀ σ U, Turn W L σ T U →
      ∀ t ∈ Icc 0 (2*π), |U t-T| ≤ δ := by
  let c := δ / (2*π)
  have hc : 0 < c := by unfold c; positivity
  have hδ : c*(2*π) = δ := div_mul_cancel₀ _ (by positivity)
  have hsmall : ∀ᶠ u in atTop, ∀ t : ℝ, |drift W L u t| < c := by
    filter_upwards [eventually_ge_atTop (0:ℝ),
      (decay (by norm_num : (0:ℝ) < 3)).eventually (gt_mem_nhds
        (show 0 < c/4 by positivity))] with u hu he
    change u*Real.exp (-3*u) < c/4 at he
    exact fun t => (drift_small hW hL hu t).trans_lt (by linarith)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hsmall
  filter_upwards [eventually_ge_atTop (M+δ)] with T hT
  intro σ U turn t ht
  have hct := (mul_le_mul_of_nonneg_left ht.2 hc.le).trans_eq hδ
  have hcU : ContinuousOn U (Icc 0 (2*π)) :=
    fun s hs => (turn.equation s hs).continuousAt.continuousWithinAt
  have hup := image_le_of_deriv_right_lt_deriv_boundary
    (f' := fun s => σ * drift W L (U s) s) (B := fun s => T+c*s) (B' := fun _ => c)
    hcU (fun s hs => (turn.equation s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [turn.start]) (fun s => by
      simpa using ((hasDerivAt_id' s).const_mul c).const_add T)
    (by
      intro s hs he
      have h := hM (U s) (by nlinarith [hs.1]) s
      apply lt_of_le_of_lt (le_abs_self _)
      rw [abs_mul,turn.sign,one_mul]
      exact h) ht
  have hlo := image_le_of_deriv_right_lt_deriv_boundary
    (f' := fun s => -(σ * drift W L (U s) s)) (B := fun s => -T+c*s) (B' := fun _ => c)
    hcU.neg (fun s hs => (turn.equation s (Ico_subset_Icc_self hs)).neg.hasDerivWithinAt)
    (by simp [turn.start]) (fun s => by
      simpa using ((hasDerivAt_id' s).const_mul c).const_add (-T))
    (by
      intro s hs he
      change -U s = -T+c*s at he
      have h := hM (U s) (by linarith [mul_le_mul_of_nonneg_left hs.2.le hc.le]) s
      apply lt_of_le_of_lt (le_abs_self _)
      rw [abs_neg,abs_mul,turn.sign,one_mul]
      exact h) ht
  change -U t ≤ -T+c*t at hlo
  rw [abs_le]
  constructor <;> linarith

theorem window {m c : ℝ} (hc : 0 < c) (hT : 1 ≤ T) (hm : |m| ≤ T) (hc' : c ≤ 1)
    (h : ∀ t ∈ Icc 0 (2*π), |U t-T| ≤ c) :
    ∃ p, 0 ≤ p ∧ p+c/T ≤ 2*π ∧
      ∀ t ∈ Icc p (p+c/T), |U t*cos (2*t) - m| ≤ 3*c := by
  have hT' : 0 < T := by linarith
  have hspan : c/T ≤ 1 := by rw [div_le_one hT']; exact hc'.trans hT
  have hf : Continuous (fun t : ℝ => T*cos (2*t)) := by fun_prop
  obtain ⟨p,hp,he⟩ := intermediate_value_Icc' (by positivity : (0:ℝ) ≤ π/2)
    hf.continuousOn (show m ∈ _ from by
      simp only [mul_zero,cos_zero,mul_one,show 2*(π/2) = π by ring,cos_pi,mul_neg_one,mem_Icc]
      exact abs_le.mp hm)
  refine ⟨p,hp.1,by linarith [hp.2,pi_gt_three],fun t ht => ?_⟩
  have hu := h t ⟨hp.1.trans ht.1,by linarith [hp.2,ht.2,pi_gt_three]⟩
  have hdiff : |cos (2*t) - cos (2*p)| ≤ 2*(c/T) :=
    (abs_cos_sub_cos_le _ _).trans (by rw [abs_le]; constructor <;> linarith [ht.1,ht.2])
  have hb : |(U t-T)*cos (2*t)| ≤ c := by
    rw [abs_mul]
    exact (mul_le_mul hu (abs_cos_le_one _) (abs_nonneg _) hc.le).trans_eq (mul_one _)
  have hd : |T*(cos (2*t) - cos (2*p))| ≤ 2*c := by
    rw [abs_mul,abs_of_pos hT']
    exact (mul_le_mul_of_nonneg_left hdiff hT'.le).trans_eq (by field_simp)
  change T * cos (2*p) = m at he
  rw [← he,show U t * cos (2*t) - T * cos (2*p) =
    (U t-T)*cos (2*t) + T*(cos (2*t) - cos (2*p)) by ring]
  exact (abs_add_le ..).trans (by linarith)


lemma dominates {a u c : ℝ} (ha : u < a) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, 2*π*(4*T*Real.exp ((T-1)*(u-4))) <
      c * Real.exp ((T+1)*(a-4)) := by
  have h := (decay (sub_pos.mpr ha)).const_mul (8*π*Real.exp (8-a-u))
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hc)] with T hT
  rw [← div_lt_iff₀ (Real.exp_pos _)]
  refine lt_of_eq_of_lt ?_ hT
  change _ = 8*π*Real.exp (8-a-u) * (T*Real.exp (-(a-u)*T))
  rw [show 2*π*(4*T*Real.exp ((T-1)*(u-4))) / Real.exp ((T+1)*(a-4)) =
    8*π*T*(Real.exp ((T-1)*(u-4)) / Real.exp ((T+1)*(a-4))) by ring,
    ← Real.exp_sub,show (T-1)*(u-4)-(T+1)*(a-4) = (8-a-u) + -(a-u)*T by ring,Real.exp_add]
  ring

lemma Turn.segment (h : Turn W L σ T U) {p q b : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ 2*π) (hb : ∀ t ∈ Icc p q, b ≤ drift W L (U t) t) :
    b*(q-p) ≤ σ*U q - σ*U p := by
  rcases hpq.eq_or_lt with rfl|hlt
  · simp
  have hsign : σ*σ = 1 := by
    have hs := congrArg (fun x : ℝ => x^2) h.sign
    simpa [← sq] using hs
  have hd (t : ℝ) (ht : t ∈ Icc p q) :
      HasDerivAt (fun t => σ*U t) (drift W L (U t) t) t := by
    have h' := (h.equation t ⟨hp.trans ht.1,ht.2.trans hq⟩).const_mul σ
    rwa [← mul_assoc,hsign,one_mul] at h'
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun s => σ*U s)
    (fun s => drift W L (U s) s) hlt
    (fun s hs => (hd _ hs).continuousAt.continuousWithinAt)
    (fun s hs => hd _ (Ioo_subset_Icc_self hs))
  exact (le_div_iff₀ (sub_pos.mpr hlt)).mp ((hb t (Ioo_subset_Icc_self ht)).trans_eq he)

/-- The dominant score determines the sign on all sufficiently small
orbits. The parameter σ is +1 when the dominant term increases U, and
-1 when it decreases U. Here U is the inverse squared radius. -/
theorem strict_turn (hW : ∀ x, W x ≤ 1) {a u c m : ℝ}
    (hu : u < a) (ha : a < 1) (hc : 0 < c) (hc' : c ≤ 1)
    (hw : ∀ x, |x-m| ≤ 3*c → a ≤ W x) (hl : ∀ x, L x ≤ u) :
    ∀ᶠ T in atTop, ∀ σ U, Turn W L σ T U → σ*T < σ*U (2*π) := by
  have hL : ∀ x, L x ≤ 1 := fun x => (hl x).trans (hu.trans ha).le
  filter_upwards [close hW hL hc,dominates hu hc,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop |m|] with T he hd h2 hm
  intro σ U turn
  have hT : 0 < T := by linarith
  have hclose := he σ U turn
  obtain ⟨p,hp,hp',hg⟩ := window hc (by linarith) hm hc' hclose
  let q := p+c/T
  have hpq : p ≤ q := le_add_of_nonneg_right (by positivity)
  let B := 4*T*Real.exp ((T-1)*(u-4))
  let C := T*Real.exp ((T+1)*(a-4))
  have hbound (t : ℝ) (ht : t ∈ Icc 0 (2*π)) : T-1 ≤ U t ∧ U t ≤ T+1 := by
    obtain ⟨hl',hr'⟩ := abs_le.mp (hclose t ht)
    constructor <;> linarith
  have hlose (t : ℝ) (ht : t ∈ Icc 0 (2*π)) : 2*U t * amp L (U t) t ≤ B := by
    have h := hbound t ht
    have h0 : 0 < U t := by linarith [h.1]
    refine mul_le_mul (by linarith [h.2] : 2*U t ≤ 4*T) ?_ (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (hl (U t*cos (2*t))) h0.le,
      mul_le_mul_of_nonpos_right h.1 (show u-4 ≤ 0 by linarith)]
  have hgeneral (t : ℝ) (ht : t ∈ Icc 0 (2*π)) : -B ≤ drift W L (U t) t := by
    have h0 : 0 < U t := by linarith [(hbound t ht).1]
    unfold drift
    linarith [hlose t ht,mul_pos h0 (show 0 < amp W (U t) t from Real.exp_pos _)]
  have hwin (t : ℝ) (ht : t ∈ Icc p q) : C-B ≤ drift W L (U t) t := by
    have ht' : t ∈ Icc 0 (2*π) := ⟨hp.trans ht.1,ht.2.trans hp'⟩
    have h := hbound t ht'
    have h0 : 0 < U t := by linarith [h.1]
    have hw' : C ≤ 2*U t * amp W (U t) t := by
      refine mul_le_mul (by linarith [h.1] : T ≤ 2*U t) ?_ (Real.exp_pos _).le (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (hw _ (hg t ht)) h0.le,
        mul_le_mul_of_nonpos_right h.2 (show a-4 ≤ 0 by linarith)]
    unfold drift
    linarith [hlose t ht']
  have h1 := turn.segment le_rfl hp (hpq.trans hp')
    (fun t ht => hgeneral _ ⟨ht.1,ht.2.trans (hpq.trans hp')⟩)
  have hmid := turn.segment hp hpq hp' hwin
  have h3 := turn.segment (hp.trans hpq) hp' le_rfl
    (fun t ht => hgeneral _ ⟨(hp.trans hpq).trans ht.1,ht.2⟩)
  change 2*π*B < c*Real.exp ((T+1)*(a-4)) at hd
  have heq : C*(q-p) = c*Real.exp ((T+1)*(a-4)) := by
    unfold q C
    rw [add_sub_cancel_left]
    field_simp
  rw [turn.start] at h1
  linarith


/-- The inverse-radius comparison gives the usual focus test in radius. -/
theorem focus_sign {P : ℝ → ℝ} {r : ℝ} (g : Germ P r)
    (he : ∀ᶠ T in atTop, ∀ U, Turn W L σ T U → σ*T < σ*U (2*π))
    (ht : Near fun x => ∃ U, Turn W L σ (1/x^2) U ∧ U (2*π) = 1/(P x)^2) :
    (LS P ↔ 0 < σ) ∧ (LAS P ↔ 0 < σ) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  obtain ⟨d,hd,ht⟩ := ht
  let δ := min (min r d) (1/(|M|+1))
  have hb : 0 < δ := lt_min (lt_min g.radius hd) (by positivity)
  have hs (x : ℝ) (hx : x ∈ Ioo 0 δ) :
      0 < P x ∧ σ * (1/x^2) < σ * (1/(P x)^2) := by
    obtain ⟨hxr,hxd,hxM⟩ : x < r ∧ x < d ∧ x < 1/(|M|+1) := by
      simpa [δ,lt_min_iff,and_assoc] using hx.2
    have hx0 := hx.1
    have hx1 : x < 1 := hxM.trans_le (div_le_self zero_le_one (by linarith [abs_nonneg M]))
    have hbound : M ≤ 1/x^2 := by
      apply le_trans (b := 1/x)
      · rw [le_div_iff₀ hx0]
        nlinarith [(lt_div_iff₀ (by positivity : 0 < |M|+1)).mp hxM,le_abs_self M]
      · exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    obtain ⟨U,turn,hU⟩ := ht x ⟨hx0,hxd⟩
    exact ⟨g.positive x ⟨hx0,hxr⟩,hU ▸ hM _ hbound U turn⟩
  have hne : Near (fun x => P x ≠ x) := by
    refine ⟨δ,hb,fun x hx he => ?_⟩
    have h' := (hs _ hx).2
    rw [he] at h'
    exact lt_irrefl _ h'
  rw [g.no_cycles hne,g.las_iff]
  suffices h : Near (fun x => P x < x) ↔ 0 < σ from ⟨h,h⟩
  constructor
  · intro hin
    obtain ⟨x,hx,hl⟩ := hin.often δ hb
    obtain ⟨hp,h'⟩ := hs _ hx
    have h1 : 1/x^2 < 1/(P x)^2 := one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    exact lt_of_not_ge fun hσ => (not_le.mpr h') (mul_le_mul_of_nonpos_left h1.le hσ)
  · intro hσ
    refine ⟨δ,hb,fun x hx => ?_⟩
    obtain ⟨hp,h'⟩ := hs _ hx
    have hl := (mul_lt_mul_iff_right₀ hσ).mp h'
    have hx0 := hx.1
    by_contra! hbad
    exact (not_le.mpr hl) (one_div_le_one_div_of_le (by positivity) (by nlinarith))

theorem finite_fixed {Q : ℝ → ℝ} (hq : AnalyticOnNhd ℝ Q (Ici 0))
    (he : ∀ᶠ T in atTop, σ*T < σ*Q T) :
    {t : ℝ | 0 < t ∧ Q t = t}.Finite := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  let A := |M|+1
  have hma : M < A := by unfold A; linarith [le_abs_self M]
  rcases analytic_finite (a := A) (hq.mono Icc_subset_Ici_self) with h|h
  · have hx : max 0 M < A := max_lt (by unfold A; positivity) hma
    obtain ⟨s,hs,hs'⟩ := exists_between hx
    have hv := hM _ (max_lt_iff.mp hs).2.le
    rw [h s ⟨(max_lt_iff.mp hs).1,hs'⟩] at hv
    exact (lt_irrefl _ hv).elim
  · apply h.subset
    rintro t ⟨ht,hq⟩
    refine ⟨⟨ht,lt_of_not_ge fun h' => ?_⟩,hq⟩
    have hh := hM t (hma.le.trans h')
    rw [hq] at hh
    exact lt_irrefl _ hh

end Plane.Return.Focus
