import Plane.CycleBranch

/-! # Every sign-changing cycle has a rational strict certificate -/

noncomputable section
namespace Plane.Cycle
open Set Filter Topology Evolution
open scoped ComplexConjugate

/-- A local transverse return along an actual periodic orbit. -/
structure ReturnData (f : Evolution ℂ) (F : ℂ → ℂ) (x : ℂ) where
  v : ℂ
  T : ℝ
  pos : 0 < T
  live : f.live x T
  fixed : f.run x T = x
  transverse : 0 < speed F v x
  branch : Branch f (x,v) T

def SignChanging (f : Evolution ℂ) (F : ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ s : ReturnData f F x, 0 ∈ closure {r | s.branch.P r < r} ∧
    0 ∈ closure {r | r < s.branch.P r}

def Hyperbolic (f : Evolution ℂ) (F : ℂ → ℂ) (x : ℂ) :=
  ∃ s : ReturnData f F x, Return.Hyperbolic s.branch.P 0

variable {f : Evolution ℂ} {F : ℂ → ℂ} {U : Set ℂ} {x : ℂ}

theorem return_exists (hc : Continuous F) (hd : f.Solves F) (hx : x ≠ 0)
    (hp : f.Returns x) (hr : F x ≠ 0) : Nonempty (ReturnData f F x) := by
  obtain ⟨T,ht,hl,he⟩ := hp
  let v := -Complex.I * F x
  have hs : 0 < speed F v x := by
    have hv : F x * conj v = (‖F x‖:ℂ)^2 * Complex.I := by
      rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
      simp only [v,map_mul,map_neg,Complex.conj_I,neg_neg]
      ring
    rw [speed,hv,← Complex.ofReal_pow]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,zero_mul,add_zero,mul_one]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hr)
  obtain ⟨a,b,hT,hw⟩ := window_exists (U := univ) hc hd hx ht hl he hs (fun _ _ => trivial)
  obtain ⟨s⟩ := hw.branch hc isOpen_univ hd hT he
  exact ⟨⟨v,T,ht,hl,he,hs,s⟩⟩

theorem Hyperbolic.changing (h : Hyperbolic f F x) : SignChanging f F x := by
  obtain ⟨s,d,hd,hp⟩ := h
  have hl : Tendsto id (𝓝[<] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hr : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he := s.branch.fixed s.fixed
  refine ⟨s,?_⟩
  rcases hd.lt_or_gt with hneg|hpos
  · have hs := hp.tendsto_slope.eventually (gt_mem_nhds hneg)
    refine ⟨mem_closure_of_tendsto hr ?_,mem_closure_of_tendsto hl ?_⟩
    · filter_upwards [hs.filter_mono (nhdsGT_le_nhdsNE _),self_mem_nhdsWithin] with y hy hy'
      rw [slope_def_field,he,sub_zero,sub_zero,div_lt_iff₀ (mem_Ioi.mp hy'),one_mul] at hy
      exact hy
    · filter_upwards [hs.filter_mono (nhdsLT_le_nhdsNE _),self_mem_nhdsWithin] with y hy hy'
      rw [slope_def_field,he,sub_zero,sub_zero,div_lt_iff_of_neg (mem_Iio.mp hy'),one_mul] at hy
      exact hy
  · have hs := hp.tendsto_slope.eventually (lt_mem_nhds hpos)
    refine ⟨mem_closure_of_tendsto hl ?_,mem_closure_of_tendsto hr ?_⟩
    · filter_upwards [hs.filter_mono (nhdsLT_le_nhdsNE _),self_mem_nhdsWithin] with y hy hy'
      rw [slope_def_field,he,sub_zero,sub_zero,lt_div_iff_of_neg (mem_Iio.mp hy'),one_mul] at hy
      exact hy
    · filter_upwards [hs.filter_mono (nhdsGT_le_nhdsNE _),self_mem_nhdsWithin] with y hy hy'
      rw [slope_def_field,he,sub_zero,sub_zero,lt_div_iff₀ (mem_Ioi.mp hy'),one_mul] at hy
      exact hy

theorem SignChanging.detect (h : SignChanging f F x) (hc : Continuous F)
    (hd : f.Solves F) (hx : x ≠ 0) (hu : IsOpen U) (hU : ∀ t ≥ 0, f.run x t ∈ U) :
    Detected f F U := by
  obtain ⟨s,hneg,hpos⟩ := h
  let l : Line := (x,s.v)
  have hn : 0 < ‖l.2‖^2 := by
    have hv : s.v ≠ 0 := by
      intro h
      have hf := s.transverse
      simp [speed,h] at hf
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
  obtain ⟨a,b,hT,hw⟩ := window_exists hc hd hx s.pos s.live s.fixed s.transverse hU
  obtain ⟨c,d,h₀,hm⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (((hw.near hc hu).and (s.branch.inside hT)).and s.branch.hits)
  have hw' (r : ℝ) (hr : r ∈ Ioo c d) := (hm hr).1.1
  obtain ⟨p,hp,hp'⟩ := mem_closure_iff.mp hneg _ isOpen_Ioo h₀
  obtain ⟨q,hq,hq'⟩ := mem_closure_iff.mp hpos _ isOpen_Ioo h₀
  have hp'' : Shift f a b false (move l p) := by
    have h₁ := hm hp
    apply (hw' _ hp).shift hd h₁.1.2 h₁.2.2
    have he : s.branch.P p < p := hp'
    change p + D f (move l p) (s.branch.time p) / ‖l.2‖^2 < p at he
    have hm' : D f (move l p) (s.branch.time p) / ‖l.2‖^2 < 0 :=
      by linarith
    change D f (move l p) (s.branch.time p) < 0
    simpa only [zero_mul] using (div_lt_iff₀ hn).mp hm'
  have hq'' : Shift f a b true (move l q) := by
    have h₁ := hm hq
    apply (hw' _ hq).shift hd h₁.1.2 h₁.2.2
    have he : q < s.branch.P q := hq'
    exact (div_pos_iff_of_pos_right hn).mp ((lt_add_iff_pos_right q).mp he)
  obtain ⟨j,hj,hj'⟩ := Rat.denseRange_cast.exists_mem_open
    (isOpen_Ioo.inter ((open_shift false).preimage (moving l))) ⟨p,hp,hp''⟩
  obtain ⟨k,hk,hk'⟩ := Rat.denseRange_cast.exists_mem_open
    (isOpen_Ioo.inter ((open_shift true).preimage (moving l))) ⟨q,hq,hq''⟩
  have ht : Test f F U a b j k l :=
    ⟨fun r hr => hw' _ (ordConnected_Ioo.uIcc_subset hj hk hr),hj',hk'⟩
  obtain ⟨m,hm'⟩ := ht.rational hc hu
  exact ⟨(m,a,b,j,k),hm'⟩

theorem detected_iff (hc : Continuous F) (hd : f.Solves F) (hu : IsOpen U)
    (h : ∀ x, Inside f U x → Hyperbolic f F x) :
    Detected f F U ↔ ExistsInside f U := by
  refine ⟨fun ht => ht.sound hd,?_⟩
  rintro ⟨x,hx⟩
  exact (h x hx).changing.detect hc hd hx.1 hu hx.2.2

end Plane.Cycle
