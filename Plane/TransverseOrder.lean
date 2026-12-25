import Plane.TransversePeak

/-! # From three successive crossings to order on the full segment -/

namespace Plane.Transverse
open Set Filter Metric Topology
open scoped ComplexConjugate

def Positive (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∀ t ∈ crossings γ a b, ∀ᶠ s in 𝓝 t,
    (s < t → (γ s).im < 0) ∧ (t < s → 0 < (γ s).im)

variable {γ : ℝ → ℂ} {a b c d x y z : ℝ}

lemma coord_inj (hi : InjOn γ (Ici 0)) :
    InjOn (fun t => (γ t).re) (crossings γ a b) := by
  intro s hs t ht he
  exact hi hs.1 ht.1 (Complex.ext he (hs.2.1.trans ht.2.1.symm))

/-- Restricting the segment as well as time prevents accumulation at
the original endpoints. -/
lemma crossings_finite (hc : ContinuousOn γ (Ici 0)) (hp : Positive γ a b)
    (hac : a < c) (hdb : d < b) (hx : 0 ≤ x) (z : ℝ) :
    (crossings γ c d ∩ Icc x z).Finite := by
  let K := Icc x z ∩ γ ⁻¹' {w : ℂ | w.im = 0 ∧ w.re ∈ Icc c d}
  have hcompact : IsCompact K := by
    refine isCompact_Icc.of_isClosed_subset
      ((hc.mono (show Icc x z ⊆ Ici 0 from fun _ h => hx.trans h.1)).preimage_isClosed_of_isClosed
        isClosed_Icc ?_) inter_subset_left
    exact (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_Icc.preimage Complex.continuous_re)
  have hd : IsDiscrete K := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro t ht
    have ht' : t ∈ crossings γ a b :=
      ⟨hx.trans ht.1.1,ht.2.1,hac.trans_le ht.2.2.1,lt_of_le_of_lt ht.2.2.2 hdb⟩
    obtain ⟨V,hV,hopen,htV⟩ := _root_.mem_nhds_iff.mp (hp _ ht')
    refine ⟨V,hopen,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨htV,ht⟩)⟩
    rintro s ⟨hsV,hs⟩
    have he : (γ s).im = 0 := hs.2.1
    rcases lt_trichotomy s t with h|h|h
    · exact (((hV hsV).1 h).ne he).elim
    · exact h
    · exact (((hV hsV).2 h).ne' he).elim
  exact (hcompact.finite hd).subset fun _ ht => ⟨ht.2,ht.1.2.1,Ioo_subset_Icc_self ht.1.2.2⟩

lemma no_peak (h : NoPeak) (hc : ContinuousOn γ (Ici 0)) (hi : InjOn γ (Ici 0))
    (hp : Positive γ a b) (hx : x ∈ crossings γ a b) (hy : y ∈ crossings γ a b)
    (hz : z ∈ crossings γ a b) (hxy : x < y) (hyz : y < z)
    (hu : (γ x).re < (γ y).re) (hv : (γ z).re < (γ y).re) : False := by
  obtain ⟨c,hac,hl⟩ := exists_between (lt_min hx.2.2.1 hz.2.2.1)
  obtain ⟨d,hd,hdb⟩ := exists_between hy.2.2.2
  obtain ⟨hlx,hlz⟩ := lt_min_iff.mp hl
  have hcy := hlx.trans hu
  let U := crossings γ c d ∩ Icc x z
  have hf : U.Finite := crossings_finite hc hp hac hdb hx.1 z
  have hx' : x ∈ U := ⟨⟨hx.1,hx.2.1,hlx,hu.trans hd⟩,le_rfl,(hxy.trans hyz).le⟩
  have hy' : y ∈ U := ⟨⟨hy.1,hy.2.1,hcy,hd⟩,hxy.le,hyz.le⟩
  have hz' : z ∈ U := ⟨⟨hz.1,hz.2.1,hlz,hv.trans hd⟩,(hxy.trans hyz).le,le_rfl⟩
  have hco : ContinuousOn (fun t => (γ t).re) U :=
    Complex.continuous_re.comp_continuousOn (hc.mono fun _ ht => ht.1.1)
  obtain ⟨m,hm,hmax⟩ := hf.isCompact.exists_isMaxOn ⟨y,hy'⟩ hco
  have hxm : x < m := hm.2.1.lt_of_ne fun he => (hu.trans_le (hmax hy')).ne (congrArg
    (fun t => (γ t).re) he)
  have hmz : m < z := hm.2.2.lt_of_ne fun he => (hv.trans_le (hmax hy')).ne' (congrArg
    (fun t => (γ t).re) he)
  obtain ⟨s,hs⟩ := (hf.inter_of_left (Iio m)).isCompact.exists_isGreatest ⟨x,hx',hxm⟩
  obtain ⟨t,ht⟩ := (hf.inter_of_left (Ioi m)).isCompact.exists_isLeast ⟨z,hz',hmz⟩
  have hsm : s < m := hs.1.2
  have hmt : m < t := ht.1.2
  refine h γ c d s m t (hcy.trans hd) hc hi (fun u h' => hp u
    ⟨h'.1,h'.2.1,hac.trans h'.2.2.1,h'.2.2.2.trans hdb⟩)
    hs.1.1.1 hm.1 ht.1.1.1 hsm hmt ?_ ?_ ?_ ?_
  · intro u hu h'
    exact not_le.mpr hu.1 (hs.2 ⟨⟨h',hs.1.1.2.1.trans hu.1.le,hu.2.le.trans hm.2.2⟩,hu.2⟩)
  · intro u hu h'
    exact not_le.mpr hu.2 (ht.2 ⟨⟨h',hm.2.1.trans hu.1.le,hu.2.le.trans ht.1.1.2.2⟩,hu.1⟩)
  · exact (hmax hs.1.1).lt_of_ne ((coord_inj hi).ne hs.1.1.1 hm.1 hsm.ne)
  · exact (hmax ht.1.1).lt_of_ne ((coord_inj hi).ne ht.1.1.1 hm.1 hmt.ne')

lemma no_trough (h : NoPeak) (hc : ContinuousOn γ (Ici 0)) (hi : InjOn γ (Ici 0))
    (hp : Positive γ a b) (hx : x ∈ crossings γ a b) (hy : y ∈ crossings γ a b)
    (hz : z ∈ crossings γ a b) (hxy : x < y) (hyz : y < z)
    (hu : (γ y).re < (γ x).re) (hv : (γ y).re < (γ z).re) : False := by
  let Γ (t : ℝ) := -conj (γ t)
  have he : crossings Γ (-b) (-a) = crossings γ a b := by
    ext u
    simp [crossings,Γ,and_comm]
  have hc' : ContinuousOn Γ (Ici 0) :=
    (Complex.conjCLE.continuous.comp_continuousOn hc).neg
  have hi' : InjOn Γ (Ici 0) := by
    intro u hu v hv he'
    exact hi hu hv (Complex.conjCLE.injective (neg_injective he'))
  have hp' : Positive Γ (-b) (-a) := by
    intro u h'
    rw [he] at h'
    simpa [Γ] using hp u h'
  exact no_peak h hc' hi' hp' (he.symm ▸ hx) (he.symm ▸ hy) (he.symm ▸ hz)
    hxy hyz (by simpa [Γ]) (by simpa [Γ])

/-- A strict descent propagates to every enclosing pair of crossings. -/
lemma descent (h : NoPeak) (hc : ContinuousOn γ (Ici 0)) (hi : InjOn γ (Ici 0))
    (hp : Positive γ a b) {u v : ℝ}
    (hx : x ∈ crossings γ a b) (hu : u ∈ crossings γ a b)
    (hv : v ∈ crossings γ a b) (hz : z ∈ crossings γ a b)
    (hxu : x ≤ u) (huv : u ≤ v) (hvz : v ≤ z)
    (hd : (γ v).re < (γ u).re) : (γ z).re < (γ x).re := by
  have hlt := huv.lt_of_ne (fun he => hd.ne (he ▸ rfl))
  have h₁ : (γ u).re ≤ (γ x).re := by
    rcases hxu.eq_or_lt with he|hl
    · rw [he]
    exact le_of_not_gt fun h' => no_peak h hc hi hp hx hu hv hl hlt h' hd
  have h₂ : (γ z).re ≤ (γ v).re := by
    rcases hvz.eq_or_lt with he|hl
    · rw [he]
    exact le_of_not_gt fun h' => no_trough h hc hi hp hu hv hz hlt hl hd h'
  exact h₂.trans_lt (hd.trans_le h₁)

theorem order_of_noPeak (h : NoPeak) : OrderLaw := by
  intro γ a b _ hc hi hp
  by_cases hs : MonotoneOn (fun t => (γ t).re) (crossings γ a b)
  · exact Or.inl hs
  right
  unfold MonotoneOn at hs
  push Not at hs
  obtain ⟨u,hu,v,hv,huv,hd⟩ := hs
  intro x hx y hy hxy
  let s := min u x
  let t := max v y
  have hs' : min u x ∈ crossings γ a b := (min_choice u x).elim (fun he => he.symm ▸ hu)
    (fun he => he.symm ▸ hx)
  have ht' : max v y ∈ crossings γ a b := (max_choice v y).elim (fun he => he.symm ▸ hv)
    (fun he => he.symm ▸ hy)
  have hst := descent h hc hi hp hs' hu hv ht' (min_le_left ..) huv (le_max_left ..) hd
  have hsx : s ≤ x := min_le_right ..
  have hyt : y ≤ t := le_max_right ..
  by_contra! hbad
  have hlt := hxy.lt_of_ne (fun he => hbad.ne (he ▸ rfl))
  have h₁ : (γ s).re ≤ (γ x).re := by
    rcases hsx.eq_or_lt with he|hl
    · rw [he]
    exact le_of_not_gt fun h' => no_trough h hc hi hp hs' hx hy hl hlt h' hbad
  have h₂ : (γ y).re ≤ (γ t).re := by
    rcases hyt.eq_or_lt with he|hl
    · rw [he]
    exact le_of_not_gt fun h' => no_peak h hc hi hp hx hy ht' hlt hl hbad h'
  exact not_le.mpr hst (h₁.trans (hbad.le.trans h₂))

end Plane.Transverse
