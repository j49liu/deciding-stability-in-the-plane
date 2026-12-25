import Plane.TransversePeak

/-! # A continuous logarithm of the secants of a simple arc

The domain of ordered pairs of distinct times is convex. Near an
upward crossing the chord from the later to the earlier point lies in
the lower half-plane. This fixes one branch for both incident arcs.
-/
noncomputable section
namespace Plane.Transverse
open Set Filter Topology Real

def pairs := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < p.2}

theorem convex_pairs : Convex ℝ pairs := by
  intro p hp q hq a b ha hb he
  change 0 ≤ a * p.1 + b * q.1 ∧ a * p.1 + b * q.1 < a * p.2 + b * q.2
  refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),?_⟩
  rcases ha.eq_or_lt with rfl|ha'
  · exact add_lt_add_of_le_of_lt (by simp) (mul_lt_mul_of_pos_left hq.2 (by linarith))
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.2 ha')
    (mul_le_mul_of_nonneg_left hq.2.le hb)

structure Lift (γ : ℝ → ℂ) where
  L : ℝ × ℝ → ℂ
  cont : ContinuousOn L pairs
  chord : ∀ p ∈ pairs, Complex.exp (L p) = γ p.1 - γ p.2

variable {γ : ℝ → ℂ} {x y z : ℝ}

theorem lift_at (hc : ContinuousOn γ (Ici 0)) (hi : InjOn γ (Ici 0)) {p : ℝ × ℝ}
    (hp : p ∈ pairs) : ∃ l : Lift γ, l.L p = Complex.log (γ p.1 - γ p.2) := by
  let := convex_pairs.contractibleSpace ⟨p,hp⟩
  let := convex_pairs.locallyPathConnectedSpace
  let F : C(pairs,ℂ) := ⟨fun q => γ q.val.1 - γ q.val.2,
    (hc.comp_continuous (continuous_fst.comp continuous_subtype_val)
      (fun q => q.property.1)).sub (hc.comp_continuous (continuous_snd.comp continuous_subtype_val)
      (fun q => q.property.1.trans q.property.2.le))⟩
  have hf (q : pairs) : F q ≠ 0 :=
    sub_ne_zero.mpr (fun he => q.property.2.ne
      (hi q.property.1 (q.property.1.trans q.property.2.le) he))
  obtain ⟨g,⟨hg,he⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := ⟨p,hp⟩) (Complex.exp_log (hf _)) (fun q => hf q)
  classical
  let L (q : ℝ × ℝ) := if h : q ∈ pairs then g ⟨q,h⟩ else 0
  have hv (q : pairs) : L q.val = g q := by simp [L,q.property]
  have hL : ContinuousOn L pairs := continuousOn_iff_continuous_domRestrict.mpr
    (g.continuous.congr (fun q => (hv q).symm))
  exact ⟨⟨L,hL,fun q hq => by rw [hv ⟨q,hq⟩]; exact congrFun he ⟨q,hq⟩⟩,
    (hv ⟨p,hp⟩).trans hg⟩

theorem interval_trap {E : Type} [TopologicalSpace E] {S : Set E} {D : E → ℝ}
    {a b : ℝ} (hk : IsPreconnected S) (hc : ContinuousOn D S)
    (hn : ∀ p ∈ S, D p ≠ a ∧ D p ≠ b)
    (hx : ∃ x ∈ S, D x ∈ Ioo a b) : ∀ p ∈ S, D p ∈ Ioo a b := by
  obtain ⟨x,hx,h⟩ := hx
  intro p hp
  constructor
  · by_contra! hu
    obtain ⟨y,hy,he⟩ := hk.intermediate_value hp hx hc (show a ∈ _ from ⟨hu,h.1.le⟩)
    exact (hn y hy).1 he
  · by_contra! hu
    obtain ⟨y,hy,he⟩ := hk.intermediate_value hx hp hc (show b ∈ _ from ⟨h.2.le,hu⟩)
    exact (hn y hy).2 he

theorem normalized (hc : ContinuousOn γ (Ici 0)) (hi : InjOn γ (Ici 0))
    (hy : 0 < y) (he : (γ y).im = 0)
    (ht : ∀ᶠ t in 𝓝 y, (t < y → (γ t).im < 0) ∧ (y < t → 0 < (γ t).im)) :
    ∃ l : Lift γ, (∀ᶠ s in 𝓝[<] y, (l.L (s,y)).im ∈ Ioo (-π) 0) ∧
      ∀ᶠ t in 𝓝[>] y, (l.L (y,t)).im ∈ Ioo (-π) 0 := by
  obtain ⟨a,b,hy',hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {t | 0 < t ∧ (t < y → (γ t).im < 0) ∧ (y < t → 0 < (γ t).im)} ∈ 𝓝 y
      from (lt_mem_nhds hy).and ht)
  let S := pairs ∩ (Ioc a y ×ˢ Ico y b)
  have hk : IsPreconnected S :=
    (convex_pairs.inter ((convex_Ioc a y).prod (convex_Ico y b))).isPreconnected
  have hneg (p : ℝ × ℝ) (hp : p ∈ S) : (γ p.1 - γ p.2).im < 0 := by
    obtain ⟨⟨_,hlt⟩,h₁,h₂⟩ := hp
    rw [Complex.sub_im,sub_neg]
    have hs := (hh (show p.1 ∈ Ioo a b from
      ⟨h₁.1,h₁.2.trans_lt hy'.2⟩)).2.1
    have hu := (hh (show p.2 ∈ Ioo a b from
      ⟨hy'.1.trans_le h₂.1,h₂.2⟩)).2.2
    rcases h₁.2.eq_or_lt with h|h
    · rw [h,he]; exact hu (h ▸ hlt)
    rcases h₂.1.eq_or_lt with h'|h'
    · rw [← h',he]; exact hs h
    exact (hs h).trans (hu h')
  have hl (s : ℝ) (hs : s ∈ Ioo a y) : (s,y) ∈ S :=
    ⟨⟨(hh ⟨hs.1,hs.2.trans hy'.2⟩).1.le,hs.2⟩,⟨hs.1,hs.2.le⟩,le_rfl,hy'.2⟩
  obtain ⟨s,hs⟩ := exists_between hy'.1
  have hd := hl s hs
  obtain ⟨l,hL⟩ := lift_at hc hi hd.1
  have hs' : ∀ q ∈ S, (l.L q).im ∈ Ioo (-π) 0 := by
    refine interval_trap (D := fun q => (l.L q).im) hk (Complex.continuous_im.comp_continuousOn (l.cont.mono inter_subset_left)) (fun p hp => ?_)
      ⟨(s,y),hd,?_⟩
    · have h := hneg p hp
      rw [← l.chord _ hp.1,Complex.exp_im] at h
      constructor <;> intro he' <;> simp [he'] at h
    · rw [hL,Complex.log_im]
      exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_neg_iff.mpr (hneg _ hd)⟩
  refine ⟨l,?_,?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hy'.1] with t hu using hs' _ (hl t hu)
  · filter_upwards [Ioo_mem_nhdsGT hy'.2] with t hu using
      hs' (y,t) ⟨⟨hy.le,hu.1⟩,⟨hy'.1,le_rfl⟩,hu.1.le,hu.2⟩

end Plane.Transverse
