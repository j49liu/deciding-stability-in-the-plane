import Plane.CycleCertificate
import Plane.ChordOrder

/-! # Bounded partial flows near an isolated equilibrium

The positive orbit and its forward limit set suffice. In particular,
no global existence hypothesis is needed on the reversed field.
-/

namespace Plane.Cycle
open Set Filter Topology Evolution Transverse

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {x y z : ℂ} {R t : ℝ}

lemma late (h : f.Trapped x R) (hy : MapClusterPt y atTop (f.run x))
    (ht : 0 ≤ t) (hl : f.live y t) : MapClusterPt (f.run y t) atTop (f.run x) := by
  refine mapClusterPt_iff_frequently.mpr fun U hU => frequently_atTop.mpr fun T => ?_
  have hf : ∃ᶠ s in atTop, f.run (f.run x s) t ∈ U :=
    hy.frequently ((continuous_at_time hl).preimage_mem_nhds hU)
  obtain ⟨s,hs,hu⟩ := frequently_atTop.mp hf (max T 0)
  obtain ⟨hsT,hs0⟩ := max_le_iff.mp hs
  refine ⟨s+t,by linarith,?_⟩
  rwa [f.evolve _ _ _ hs0 ht (h _ (add_nonneg hs0 ht)).1]

lemma trap_cluster (h : f.Trapped x R) (hy : MapClusterPt y atTop (f.run x)) :
    f.Trapped y R := by
  have hb (t : ℝ) (ht : 0 ≤ t) (hl : f.live y t) : ‖f.run y t‖ ≤ R :=
    h.bound_cluster (late h hy ht hl)
  exact fun t ht => ⟨f.continuation y R hb _ ht,hb t ht (f.continuation y R hb _ ht)⟩

lemma nonzero (h : f.Trapped x R) (hn : ¬ f.Attracted x) : x ≠ 0 := by
  rintro rfl
  exact hn ⟨fun t ht => (h t ht).1,tendsto_const_nhds.congr'
    ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => (f.fixed _ ht).symm)⟩

lemma next_orbit (h : f.Trapped x R) (hn : ¬ f.Attracted x) (hs : f.LS) :
    ∃ y, MapClusterPt y atTop (f.run x) ∧ f.Trapped y R ∧ ¬ f.Attracted y := by
  have hh : ∃ᶠ t in atTop, f.run x t ∈ Metric.closedBall (0:ℂ) R :=
    ((eventually_ge_atTop (0:ℝ)).mono fun t ht =>
      mem_closedBall_zero_iff.mpr (h t ht).2).frequently
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall _ _).exists_mapClusterPt_of_frequently hh
  have hb := trap_cluster h hy
  refine ⟨y,hy,hb,fun ha => hn ⟨fun _ ht => (h _ ht).1,Metric.tendsto_atTop.mpr ?_⟩⟩
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := hs ε hε
  obtain ⟨t,ht,ht'⟩ := ((ha.small hδ).and (eventually_ge_atTop 0)).exists
  have hv : ∃ᶠ s in atTop, ‖f.run x s‖ < δ :=
    (late h hy ht' (hb t ht').1).frequently
      ((isOpen_lt continuous_norm continuous_const).mem_nhds ht)
  obtain ⟨s,hs0,hs'⟩ := frequently_atTop.mp hv 0
  refine ⟨s,fun u hu => ?_⟩
  have hup := sub_nonneg.mpr hu
  have heq := f.evolve x s (u-s) hs0 hup (h _ (add_nonneg hs0 hup)).1
  rw [add_sub_cancel] at heq
  rw [dist_zero_right,heq]
  exact (hsmall _ hs' _ hup).2

variable (C : Chart F z)

lemma upright (hd : f.Solves F) (h : f.Trapped x R)
    (t : ℝ) (ht : 0 ≤ t) (hy : f.run x t ∈ C.carrier) :
    ∀ᶠ s in 𝓝 t, (s < t → C.H (f.run x s) < 0) ∧ (t < s → 0 < C.H (f.run x s)) := by
  have hp : 0 < C.speed (f.run x t) := lt_trans (by norm_num) (C.bound _ hy.1 hy.2)
  have h := C.derivative (f.run x) t (hd x t ht (h _ ht).1)
  have he := eventually_nhdsWithin_iff.mp (h.tendsto_slope.eventually (lt_mem_nhds hp))
  filter_upwards [he] with s hs
  by_cases hst : s = t
  · subst s; simp
  have hh := hs hst
  rw [slope_def_field,hy.1,sub_zero] at hh
  constructor
  · intro hlt
    exact (div_pos_iff.mp hh).resolve_left (fun h => (sub_neg.mpr hlt).not_ge h.2.le) |>.1
  · intro hlt
    exact (div_pos_iff.mp hh).resolve_right (fun h => (sub_pos.mpr hlt).not_ge h.2.le) |>.1


lemma visits (hd : f.Solves F) (h : f.Trapped x R)
    (hy : MapClusterPt y atTop (f.run x)) (ht : 0 < t) (hx : f.run y t ∈ C.carrier)
    {P : ℝ → Prop} (hp : ∀ᶠ a in 𝓝 (C.X (f.run y t)), P a) (M : ℝ) :
    ∃ s, M ≤ s ∧ 0 ≤ s ∧ f.run x s ∈ C.carrier ∧ P (C.X (f.run x s)) := by
  have hty := trap_cluster h hy
  obtain ⟨V,hV,hv,hmem⟩ := mem_nhds_iff.mp (inter_mem hp (isOpen_Ioo.mem_nhds
    (show C.X (f.run y t) ∈ Ioo C.a C.b from hx.2)))
  let W := {w : ℂ × ℝ | f.live w.1 w.2 ∧ C.X (f.run w.1 w.2) ∈ V}
  have hw : IsOpen W := (C.contX.comp_continuousOn f.continuous).isOpen_inter_preimage f.domain hv
  have hh : ∀ᶠ s in 𝓝 t, (y,s) ∈ W :=
    (hw.preimage (continuous_const.prodMk continuous_id)).eventually_mem
      ⟨(hty t ht.le).1,hmem⟩
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hh.and (upright C hd hty _ ht.le hx)).and (lt_mem_nhds ht))
  obtain ⟨u,hau,hu⟩ := exists_between hab.1
  obtain ⟨v,hv',hvb⟩ := exists_between hab.2
  have huv := hu.trans hv'
  have hu' := hs (show u ∈ Ioo a b from ⟨hau,hu.trans hab.2⟩)
  have hv'' := hs (show v ∈ Ioo a b from ⟨hab.1.trans hv',hvb⟩)
  have hpos : 0 < u := hu'.2
  have hw' : IsOpen {w : ℂ | ∀ s ∈ Icc u v, (w,s) ∈ W} :=
    compact_open isCompact_Icc hw
  have hneigh : ∀ᶠ p in 𝓝 y, (∀ s ∈ Icc u v, (p,s) ∈ W) ∧
      C.H (f.run p u) < 0 ∧ 0 < C.H (f.run p v) := by
    have h₁ := (C.contH.continuousAt.comp (continuous_at_time (hty u hpos.le).1)).tendsto
    have h₂ := (C.contH.continuousAt.comp
      (continuous_at_time (hty v (hpos.trans huv).le).1)).tendsto
    exact (hw'.eventually_mem (x := y) (fun s h =>
      (hs (show s ∈ Ioo a b from ⟨hau.trans_le h.1,h.2.trans_lt hvb⟩)).1.1)).and
      ((h₁.eventually (gt_mem_nhds (hu'.1.2.1 hu))).and
        (h₂.eventually (lt_mem_nhds (hv''.1.2.2 hv'))))
  obtain ⟨w,hwM,hW,h₁,h₂⟩ := frequently_atTop.mp (hy.frequently hneigh) (max M 0)
  obtain ⟨hMw,h0⟩ := max_le_iff.mp hwM
  have hc : ContinuousOn (C.H ∘ f.run (f.run x w)) (Icc u v) :=
    C.contH.comp_continuousOn ((continuous_run (hW v (right_mem_Icc.mpr huv.le)).1).mono
      (Icc_subset_Icc_left hpos.le))
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc huv.le hc (show (0:ℝ) ∈ _ from ⟨h₁.le,h₂.le⟩)
  have hhr := hV (hW r hr).2
  have hr0 := hpos.le.trans hr.1
  have hwr := add_nonneg h0 hr0
  refine ⟨w+r,by linarith,hwr,?_⟩
  rw [f.evolve _ _ _ h0 hr0 (h _ hwr).1]
  exact ⟨⟨he,hhr.2⟩,hhr.1⟩

lemma blocked (hd : f.Solves F) (h : f.Trapped x R) (hr : f.Reverses b)
    (hn : ¬ f.Returns x) (hy : MapClusterPt y atTop (f.run x))
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hs : f.run y u ∈ C.carrier) (ht : f.run y v ∈ C.carrier)
    (hlt : C.X (f.run y u) < C.X (f.run y v)) : False := by
  let γ := C.φ ∘ f.run x
  have hγ : ContinuousOn γ (Ici 0) := C.cont.comp_continuousOn
    (f.continuous.comp (f := fun t => (x,t))
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht => (h t ht).1))
  have hi : InjOn γ (Ici 0) := by
    intro m hm n hn' he
    have he' : f.run x m = f.run x n := C.inj he
    rcases lt_trichotomy m n with hl|hl|hl
    · exact (hn (hr.returns_of_twice hm hl (h _ hn').1 he')).elim
    · exact hl
    · exact (hn (hr.returns_of_twice hn' hl (h _ hm).1 he'.symm)).elim
  have ho := crossing_order γ C.a C.b C.span hγ hi (fun t ht => upright C hd h _ ht.1 ht.2)
  obtain ⟨m,hl,hg⟩ := exists_between hlt
  have hleft := visits C hd h hy hu hs (gt_mem_nhds hl)
  have hright := visits C hd h hy hv ht (lt_mem_nhds hg)
  rcases ho with ho|ho
  · obtain ⟨n,_,hn,h₁,h₂⟩ := hright 0
    obtain ⟨k,hnk,hk,h₃,h₄⟩ := hleft n
    exact not_le.mpr (h₄.trans h₂) (ho ⟨hn,h₁⟩ ⟨hk,h₃⟩ hnk)
  · obtain ⟨n,_,hn,h₁,h₂⟩ := hleft 0
    obtain ⟨k,hnk,hk,h₃,h₄⟩ := hright n
    exact not_le.mpr (h₂.trans h₄) (ho ⟨hn,h₁⟩ ⟨hk,h₃⟩ hnk)

theorem no_chain (hc : Continuous F) (hd : f.Solves F) (hr : f.Reverses b)
    (h : f.Trapped x R) (hxn : x ≠ 0)
    (hz : ∀ z, z ≠ 0 → ‖z‖ ≤ R → F z ≠ 0)
    (ha : ∀ z, z ≠ 0 → f.Trapped z R → ¬ f.Returns z)
    (hy : MapClusterPt y atTop (f.run x)) (hyn : y ≠ 0)
    (hz' : MapClusterPt z atTop (f.run y)) (hzn : z ≠ 0) : False := by
  have hy' := trap_cluster h hy
  have htz := trap_cluster hy' hz'
  have hw := hr.nonzero hzn zero_le_one (htz 1 zero_le_one).1
  obtain ⟨C⟩ := chart_exists hc (hz _ hw (htz 1 zero_le_one).2)
  have hv := visits C hd hy' hz' one_pos C.center
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨u,hu,_,hu',_⟩ := hv 1
  obtain ⟨v,hv,_,hv',_⟩ := hv (u+1)
  have hu0 : 0 < u := by linarith
  have huv : u < v := by linarith
  have hv0 := hu0.trans huv
  have hnx := ha _ hxn h
  have hne : C.X (f.run y u) ≠ C.X (f.run y v) := by
    intro he
    have heq : f.run y u = f.run y v := C.inj (Complex.ext he (hu'.1.trans hv'.1.symm))
    exact ha _ hyn hy'
      (hr.returns_of_twice hu0.le huv (hy' v hv0.le).1 heq)
  rcases hne.lt_or_gt with hlt|hgt
  · exact blocked C hd h hr hnx hy u v hu0 hv0 hu' hv' hlt
  · exact blocked C hd h hr hnx hy v u hv0 hu0 hv' hu' hgt

/-- Localized Poincaré--Bendixson test. Two successive limit sets
would force two different crossings in the first limit set. -/
theorem attracted (hc : Continuous F) (hd : f.Solves F) (hr : f.Reverses b)
    (hs : f.LS) (h : f.Trapped x R)
    (hz : ∀ z, z ≠ 0 → ‖z‖ ≤ R → F z ≠ 0)
    (ha : ∀ z, z ≠ 0 → f.Trapped z R → ¬ f.Returns z) : f.Attracted x := by
  by_contra hn
  obtain ⟨y,hy,hy',hyn⟩ := next_orbit h hn hs
  obtain ⟨z,hz',htz,hzn⟩ := next_orbit hy' hyn hs
  exact no_chain hc hd hr h (nonzero h hn) hz ha hy (nonzero hy' hyn)
    hz' (nonzero htz hzn)

end Plane.Cycle
