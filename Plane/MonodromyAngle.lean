import Plane.Slit
import Plane.LocalAttraction

/-!
# A branch of the argument on a slit orbit

The angle is measured relative to the opposite ray. Its derivative at
a crossing of a given ray is the normal speed there divided by radius.
A regular level crossed only in one sense cannot recur.
-/

noncomputable section
namespace Plane.Monodromy
open Plane.Evolution Plane.Slit Filter Topology Set
open scoped ComplexConjugate

def On (v z : ℂ) := ∃ r > 0, z = pt v r
def phase (v z : ℂ) := (Complex.log (z * (-conj v))).im

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {v w x z : ℂ} {t r : ℝ}

lemma norm_pt (hv : ‖v‖ = 1) (hr : 0 ≤ r) : ‖pt v r‖ = r := by
  rw [pt,norm_mul,hv,mul_one,Complex.norm_real,Real.norm_of_nonneg hr]

lemma unit_ne (hv : ‖v‖ = 1) : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)

lemma slit (hv : ‖v‖ = 1) (hz : z ≠ 0) (hn : ¬ On v z) : z * (-conj v) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff,mul_neg,Complex.neg_re,Complex.neg_im]
  by_cases he : side v z = 0
  · left
    rw [neg_pos]
    change proj v z < 0
    by_contra! h
    rcases h.eq_or_lt with h|h
    · apply hz
      simpa [pt,← h] using recover hv he
    exact hn ⟨_,h,recover hv he⟩
  · exact .inr (neg_ne_zero.mpr he)

lemma angle_eq (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hz : z ≠ 0) :
    phase v z = phase v w ↔ ‖z‖⁻¹ • z = w := by
  have hn : -conj v ≠ 0 := by simp [unit_ne hv]
  simp only [phase,Complex.log_im]
  rw [Complex.arg_eq_arg_iff (mul_ne_zero hz hn) (mul_ne_zero (unit_ne hw) hn),
    norm_mul,norm_mul,norm_neg,Complex.norm_conj,hv,hw,one_mul,mul_one,
    Complex.ofReal_one,one_div,Complex.real_smul,Complex.ofReal_inv,← mul_assoc,
    mul_left_inj' hn]

lemma angle_deriv (hv : ‖v‖ = 1) (hd : f.Solves F) (ht : 0 ≤ t) (hl : f.live x t)
    (hn : f.run x t ≠ 0) (he : ¬ On v (f.run x t)) :
    HasDerivAt (fun s => phase v (f.run x s)) (F (f.run x t) / f.run x t).im t := by
  have ha := ((hd x t ht hl).mul_const (-conj v)).clog_real (slit hv hn he)
  rw [mul_div_mul_right _ _ (show -conj v ≠ 0 by simp [unit_ne hv])] at ha
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ha

lemma single {u d : ℝ → ℝ} (hd : ∀ᶠ t in atTop, HasDerivAt u (d t) t)
    (hs : ∀ᶠ t in atTop, u t = 0 → 0 < d t) : ¬ ∃ᶠ t in atTop, u t = 0 := by
  intro hf
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hd.and hs)
  obtain ⟨t,ht,ht'⟩ := frequently_atTop.mp hf T
  have h := Transverse.transverse (hT t ht).1 ht' ((hT t ht).2 ht')
  obtain ⟨s,hs,hs'⟩ := (Eventually.and (show ∀ᶠ s in 𝓝[>] t, s ∈ Ioi t from self_mem_nhdsWithin)
    (h.filter_mono nhdsWithin_le_nhds)).exists
  have hsp := hs'.2 hs
  obtain ⟨v,hv,hv'⟩ := frequently_atTop.mp hf s
  have hst := ht.trans (le_of_lt hs)
  let S := Icc s v ∩ u ⁻¹' {0}
  have hc : ContinuousOn u (Icc s v) :=
    fun y hy => (hT y (hst.trans hy.1)).1.continuousAt.continuousWithinAt
  have hk : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨y,hy,hmin⟩ := hk.exists_isMinOn ⟨v,right_mem_Icc.mpr hv,hv'⟩ continuousOn_id
  have hy' : u y = 0 := hy.2
  have hsy := hy.1.1.lt_of_ne (fun he => hsp.ne' (he.symm ▸ hy'))
  have hd' := hT y (hst.trans hy.1.1)
  have h' := Transverse.transverse hd'.1 hy' (hd'.2 hy')
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h'.and (lt_mem_nhds hsy))
  obtain ⟨p,hap,hpy⟩ := exists_between hab.1
  have hp := hsub (show p ∈ Ioo a b from ⟨hap,hpy.trans hab.2⟩)
  have hps : s < p := hp.2
  obtain ⟨q,hq,hq'⟩ := intermediate_value_Icc' hps.le
    (hc.mono (Icc_subset_Icc_right (hpy.le.trans hy.1.2))) (show 0 ∈ _ from
      ⟨(hp.1.1 hpy).le,hsp.le⟩)
  exact hpy.not_ge ((hmin (show q ∈ S from
    ⟨⟨hq.1,hq.2.trans (hpy.le.trans hy.1.2)⟩,hq'⟩) : y ≤ q).trans hq.2)

end Plane.Monodromy
