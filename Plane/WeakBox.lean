import Plane.WeakProfile

/-!
# A uniform passage box for a weak corner

The upper barrier uses a fixed lower bound on the logarithmic slope.
The lower barrier may depend on the length of the individual traversal.
-/
noncomputable section
namespace Plane.Weak
open Filter Topology Real Set
open Foliate.Circuit.Hyper (barrier barrier_deriv barrier_bounds)

variable {k : ℕ} {γ q L b : ℝ} {M f : P → ℝ} {e : OpenPartialHomeomorph P P}
    {U : Set P} {z : ℝ → ℝ}

private theorem sandwich {V : ℝ → ℝ → ℝ} {H : ℝ} (hH : 0 < H)
    (hb : 0 < b) (hL : 0 < L) (hz : z 0 = b)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt z (V t (z t)) t)
    (he : ∀ t ∈ Icc (0:ℝ) 1, ∀ w ∈ Ioc 0 b,
      ∃ u, u ∈ Ioo 1 H ∧ V t w = -(u*L)*w) :
    ∀ t ∈ Icc (0:ℝ) 1, z t ∈ Ioc 0 b ∧ z t ≤ barrier b L 1 t := by
  have hu : ∀ t ∈ Icc (0:ℝ) 1, z t ≤ barrier b L 1 t := by
    apply image_le_of_deriv_right_lt_deriv_boundary (f' := fun t => V t (z t))
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [hz,barrier]) (barrier_deriv b L 1)
    intro t ht ht'
    rw [ht']
    obtain ⟨u,hu,he'⟩ := he t (Ico_subset_Icc_self ht) _
      (barrier_bounds hb hL one_pos ht.1)
    rw [he']
    exact mul_lt_mul_of_pos_right (neg_lt_neg (mul_lt_mul_of_pos_right hu.1 hL))
      (barrier_bounds hb hL one_pos ht.1).1
  have hv : ∀ t ∈ Icc (0:ℝ) 1, -z t ≤ -barrier b L H t := by
    apply image_le_of_deriv_right_lt_deriv_boundary (f := fun t => -z t)
      (f' := fun t => -V t (z t)) (B := fun t => -barrier b L H t)
      (fun t ht => (hd t ht).neg.continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).neg.hasDerivWithinAt)
      (by simp [hz,barrier]) (fun t => (barrier_deriv b L H t).neg)
    intro t ht ht'
    rw [neg_inj.mp ht']
    obtain ⟨u,hu,he'⟩ := he t (Ico_subset_Icc_self ht) _ (barrier_bounds hb hL hH ht.1)
    rw [he',neg_lt_neg_iff]
    exact mul_lt_mul_of_pos_right (neg_lt_neg (mul_lt_mul_of_pos_right hu.2 hL))
      (barrier_bounds hb hL hH ht.1).1
  intro t ht
  exact ⟨⟨(barrier_bounds hb hL hH ht.1).1.trans_le (neg_le_neg_iff.mp (hv t ht)),
    (hu t ht).trans (barrier_bounds hb hL one_pos ht.1).2⟩,hu t ht⟩


structure Ready (f : P → ℝ) (k : ℕ) (γ : ℝ) (M : P → ℝ)
    (e : OpenPartialHomeomorph P P) (U : Set P) (p : P) : Prop where
  analytic : AnalyticAt ℝ M p
  small : |p.1 * M p| < 1
  mem : e.symm p ∈ U
  inverse : AnalyticAt ℝ e.symm p
  right : e (e.symm p) = p
  push : 0 < p.1 → fderiv ℝ e.symm p (motion k γ M p) = slope k γ M p • field f (e.symm p)

theorem Additive.ready (h : Additive f k γ M e) (hu : U ∈ 𝓝 0) :
    ∀ᶠ p in 𝓝 (0:P), Ready f k γ M e U p := by
  have ht : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [h.inverse_origin] using h.inverse.continuousAt.tendsto
  have hs : ContinuousAt (fun p : P => |p.1 * M p|) 0 :=
    (continuousAt_fst.mul h.remainder.continuousAt).abs
  have he : (0:P) ∈ e.target := h.origin ▸ e.map_source h.source
  have h₀ : |(0:P).1 * M 0| < 1 := by simp
  filter_upwards [h.remainder.eventually_analyticAt,hs.eventually (gt_mem_nhds h₀),
    ht hu,h.inverse.eventually_analyticAt,e.open_target.eventually_mem he,h.inverse_push]
    with p ha hb hc hd hp hf
  exact ⟨ha,hb,hc,hd,e.right_inv hp,hf⟩

def lift (e : OpenPartialHomeomorph P P) (k : ℕ) (q L : ℝ) (z : ℝ → ℝ) (t : ℝ) :=
  e.symm (path k q L t,z t)

structure Inside (f : P → ℝ) (k : ℕ) (γ : ℝ) (M : P → ℝ)
    (e : OpenPartialHomeomorph P P) (U : Set P) (q b L : ℝ) (z : ℝ → ℝ) (t : ℝ) : Prop where
  height : z t ∈ Ioc 0 b
  bound : z t ≤ barrier b L 1 t
  analytic : AnalyticAt ℝ M (path k q L t,z t)
  mem : lift e k q L z t ∈ U
  fst : 0 < (lift e k q L z t).1
  snd : 0 < (lift e k q L z t).2
  motion : ∃ r : ℝ, L < r ∧ HasDerivAt (lift e k q L z) (r • field f (lift e k q L z t)) t

theorem Additive.box (h : Additive f k γ M e) (hu : U ∈ 𝓝 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ q in atTop, 0 < q ∧ ∀ b L : ℝ, b ∈ Ioo 0 ε → 0 < L →
      ∀ z : ℝ → ℝ, z 0 = b →
        (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt z (actionVelocity M k q γ L t (z t)) t) →
        ∀ t ∈ Icc (0:ℝ) 1, Inside f k γ M e U q b L z t := by
  obtain ⟨ε,hε,hr⟩ := Metric.eventually_nhds_iff.mp (h.ready hu)
  refine ⟨ε,hε,?_⟩
  filter_upwards [(root_tends h.order).eventually (gt_mem_nhds hε),
    eventually_gt_atTop (|γ|+2)] with q hroot hlarge
  have hq : 0 < q := by linarith [abs_nonneg γ]
  refine ⟨hq,?_⟩
  intro b L hb hL y hy hd
  have hs (t) (ht : t ∈ Icc (0:ℝ) 1) (w) (hw : w ∈ Ioc 0 b) :
      Ready f k γ M e U (path k q L t,w) := by
    have hx := path_bounds h.order hq hL ht
    apply hr
    rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hx.1,abs_of_pos hw.1]
    exact max_lt (hx.2.trans_lt hroot) (hw.2.trans_lt hb.2)
  have hslope (t) (ht : t ∈ Icc (0:ℝ) 1) (w) (hw : w ∈ Ioc 0 b) :
      slope k γ M (path k q L t,w) ∈ Ioo 1 (2*q*exp L) := by
    have h₁ := abs_lt.mp (hs t ht w hw).small
    have hl : q ≤ q * exp (L*(1-t)) := le_mul_of_one_le_right hq.le
      (one_le_exp_iff.mpr (mul_nonneg hL.le (sub_nonneg.mpr ht.2)))
    have hh : q * exp (L*(1-t)) ≤ q * exp L := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_of_le_one_right hL.le (sub_le_self _ ht.1))) hq.le
    simp only [slope,path_pole h.order hq,mem_Ioo]
    constructor <;> linarith [le_abs_self γ,neg_le_abs γ]
  have hh := sandwich (H := 2*q*exp L) (by positivity) hb.1 hL hy hd
    (fun t ht w hw => ⟨_,hslope t ht w hw,velocity_eq h.order hq M γ L t w⟩)
  intro t ht
  obtain ⟨hw,hb'⟩ := hh t ht
  let p : P := (path k q L t,y t)
  have hp : Ready f k γ M e U p := hs t ht _ hw
  have hx : 0 < p.1 := (path_bounds h.order hq hL ht).1
  have hv : 0 < (e.symm p).1 := (h.positive _).mp (by rwa [hp.right])
  have hv' : (e.symm p).2 = y t := (h.height _).symm.trans (congrArg Prod.snd hp.right)
  refine ⟨hw,hb',hp.analytic,hp.mem,hv,hv'.trans_gt hw.1,L * slope k γ M p,
    lt_mul_of_one_lt_right hL (hslope t ht _ hw).1,?_⟩
  have hc : HasDerivAt (fun s => (path k q L s,y s)) (L • motion k γ M p) t := by
    have hd' := hd t ht
    rw [velocity_eq h.order hq] at hd'
    have hy' : HasDerivAt y (L * (-slope k γ M p * y t)) t := by
      convert! hd' using 1
      unfold p
      ring
    exact (path_deriv hq k L t).prodMk hy'
  have he := hp.inverse.differentiableAt.hasFDerivAt.comp_hasDerivAt t hc
  rw [map_smul,hp.push hx,smul_smul] at he
  exact he

end Plane.Weak
