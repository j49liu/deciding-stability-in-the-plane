import Plane.OscMaximal
import Plane.EulerDefs
import Plane.FlowLimit

/-!
# Departure through a narrowing strip

X is the longitudinal coordinate. The two curved faces are the zero
set of a single barrier g. The strip includes its tip and the exit cap
X = δ. We only require inequalities on the strip and derivatives of g
on its faces away from the tip.
-/

noncomputable section
namespace Plane.Departure
open Set Metric Filter Topology Evolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Strip (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  X : E →L[ℝ] ℝ
  g : E → ℝ
  δ : ℝ
  pos : 0 < δ
  cont : Continuous g
  compact : IsCompact {z | 0 ≤ X z ∧ X z ≤ δ ∧ g z ≤ 0}
  tip : ∀ z, X z = 0 → g z ≤ 0 → z = 0
  starts : ∀ ε : ℝ, 0 < ε → ∃ z, ‖z‖ < ε ∧ 0 < X z ∧ X z < δ ∧ g z < 0

namespace Strip

variable (S : Strip E) {F : E → E} {f b : Evolution E} {z : E}

def K := {z | 0 ≤ S.X z ∧ S.X z ≤ S.δ ∧ S.g z ≤ 0}
def U := {z | 0 < S.X z ∧ S.X z < S.δ ∧ S.g z < 0}
def cap := {z | z ∈ S.K ∧ S.X z = S.δ}

def Progress (F : E → E) :=
  ∀ z ∈ S.K, 0 < S.X z → 0 < S.X (F z)

def Inward (F : E → E) :=
  ∀ z ∈ S.K, 0 < S.X z → S.g z = 0 →
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt S.g L z ∧ L (F z) < 0

theorem openU : IsOpen S.U :=
  (isOpen_lt continuous_const S.X.continuous).inter
    ((isOpen_lt S.X.continuous continuous_const).inter (isOpen_lt S.cont continuous_const))

theorem subset : S.U ⊆ S.K := fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩

theorem nonzero (h : z ∈ S.U) : z ≠ 0 :=
  fun hz => h.1.ne (by rw [hz,map_zero])

theorem positive (h : z ∈ S.K) (hn : z ≠ 0) : 0 < S.X z :=
  h.1.lt_of_ne fun he => hn (S.tip z he.symm h.2.2)

private theorem left_contact {u : ℝ → ℝ} {s d : ℝ} (hs : 0 < s)
    (hl : ∀ t ∈ Ioo 0 s, u t < u s) (hd : HasDerivAt u d s) : 0 ≤ d := by
  refine ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE s)) ?_
  filter_upwards [Ioo_mem_nhdsLT hs] with t ht
  rw [slope_def_field]
  exact (div_pos_of_neg_of_neg (sub_neg.mpr (hl t ht)) (sub_neg.mpr ht.2)).le

theorem first_exit (hr : Reverses f b) (hf : Euler.Traces f F) (hi : S.Inward F)
    (hz : z ∈ S.U) {T : ℝ} (ht : 0 ≤ T) (hl : f.live z T) (hout : f.run z T ∉ S.U) :
    ∃ s ∈ Icc 0 T, f.run z s ∈ S.cap ∧
      (∀ t ∈ Icc 0 s, f.run z t ∈ S.K) ∧ 0 ≤ S.X (F (f.run z s)) := by
  let A := Icc 0 T ∩ f.run z ⁻¹' S.Uᶜ
  have ha : IsCompact A := isCompact_Icc.of_isClosed_subset
    ((continuous_run hl).preimage_isClosed_of_isClosed isClosed_Icc S.openU.isClosed_compl)
    inter_subset_left
  obtain ⟨s,hs,hmin⟩ := ha.exists_isLeast ⟨T,right_mem_Icc.mpr ht,hout⟩
  have hn : f.run z s ∉ S.U := hs.2
  have hp : 0 < s := hs.1.1.lt_of_ne (fun h => hn (by rwa [← h,f.start]))
  have hprev (t : ℝ) (h : t ∈ Ico 0 s) : f.run z t ∈ S.U := by
    by_contra h'
    exact h.2.not_ge (hmin (show t ∈ A from ⟨⟨h.1,h.2.le.trans hs.1.2⟩,h'⟩))
  have hls := live_mono hl hs.1
  have hd := hf z s hp.le hls
  have hK : f.run z s ∈ S.K := by
    have hc : IsClosed S.K := S.compact.isClosed
    apply hc.mem_of_tendsto (hd.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio s)))
    filter_upwards [Ioo_mem_nhdsLT hp] with t h using S.subset (hprev t ⟨h.1.le,h.2⟩)
  have hx := S.positive hK (hr.nonzero (S.nonzero hz) hp.le hls)
  have hg : S.g (f.run z s) < 0 := by
    refine hK.2.2.lt_of_ne fun he => ?_
    obtain ⟨L,hL,hneg⟩ := hi _ hK hx he
    apply hneg.not_ge
    apply left_contact hp _ (hL.comp_hasDerivAt s hd)
    intro t h
    exact (hprev t ⟨h.1.le,h.2⟩).2.2.trans_eq he.symm
  have he := hK.2.1.eq_of_not_lt (fun hh => hn ⟨hx,hh,hg⟩)
  refine ⟨s,hs.1,⟨hK,he⟩,?_,left_contact hp ?_ (S.X.hasFDerivAt.comp_hasDerivAt s hd)⟩
  · intro t h
    rcases h.2.eq_or_lt with rfl|ht'
    · exact hK
    · exact S.subset (hprev t ⟨h.1,ht'⟩)
  · intro t h
    exact (hprev t ⟨h.1.le,h.2⟩).2.1.trans_eq he.symm


omit [NormedSpace ℝ E] in
/-- Strict progress on a compact set prevents a complete forward orbit
in the set. This avoids fixing a power lower bound on the velocity. -/
private theorem impossible {u : ℝ → E} {v : ℝ → ℝ} {D : E → ℝ} {A : Set E} {B : ℝ}
    (hA : IsCompact A) (hD : Continuous D) (hp : ∀ x ∈ A, 0 < D x)
    (hm : ∀ t, 0 ≤ t → u t ∈ A) (hd : ∀ t, 0 ≤ t → HasDerivAt v (D (u t)) t)
    (hb : ∀ t, 0 ≤ t → v t ≤ B) : False := by
  obtain ⟨y,hy,hmin⟩ := hA.exists_isMinOn ⟨u 0,hm _ le_rfl⟩ hD.continuousOn
  have hpos := hp _ hy
  obtain ⟨T,hT⟩ := exists_gt (max 0 ((B-v 0)/D y))
  rw [max_lt_iff] at hT
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope v (D ∘ u) hT.1
    (fun t h => (hd t h.1).continuousAt.continuousWithinAt) (fun t h => hd t h.1.le)
  rw [sub_zero] at he
  have hv : D y ≤ D (u t) := hmin (hm t ht.1.le)
  linarith [(le_div_iff₀ hT.1).mp (hv.trans_eq he),(div_lt_iff₀ hpos).mp hT.2,hb T hT.1.le]

def Trapped (f : Evolution E) (z : E) :=
  ∀ t, 0 ≤ t → f.live z t ∧ f.run z t ∈ S.K

private theorem reaches (hr : Reverses f b) (hf : Euler.Traces f F)
    (hc : Continuous F) (hp : S.Progress F) (hi : S.Inward F) (hz : z ∈ S.U) :
    ∃ s : ℝ, 0 ≤ s ∧ f.live z s ∧ f.run z s ∈ S.cap ∧
      ∀ t ∈ Icc 0 s, f.run z t ∈ S.K := by
  by_cases hout : ∃ T, 0 ≤ T ∧ f.live z T ∧ f.run z T ∉ S.U
  · obtain ⟨T,ht,hl,hout⟩ := hout
    obtain ⟨s,hs,hcap,hstay,_⟩ := S.first_exit hr hf hi hz ht hl hout
    exact ⟨s,hs.1,live_mono hl hs,hcap,hstay⟩
  push Not at hout
  obtain ⟨R,hR⟩ := S.compact.isBounded.exists_norm_le
  have hl := f.continuation z R (fun t ht h => hR _ (S.subset (hout _ ht h)))
  have hU (t : ℝ) (ht : 0 ≤ t) := hout t ht (hl t ht)
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (S.X ∘ f.run z) (S.X (F (f.run z t))) t :=
    S.X.hasFDerivAt.comp_hasDerivAt t (hf z t ht (hl _ ht))
  have hm : MonotoneOn (S.X ∘ f.run z) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t h => (hd t h).continuousAt.continuousWithinAt)
      (fun t h => (hd t (interior_subset h)).hasDerivWithinAt) ?_
    exact fun t h => (hp _ (S.subset (hU _ (interior_subset h))) (hU _ (interior_subset h)).1).le
  let A := S.K ∩ {x | S.X z ≤ S.X x}
  have ha : IsCompact A := S.compact.inter_right (isClosed_le continuous_const S.X.continuous)
  apply False.elim
  refine impossible (u := f.run z) (B := S.δ) ha (S.X.continuous.comp hc)
    (fun y hy => hp y hy.1 (hz.1.trans_le hy.2)) ?_ hd (fun t ht => (hU _ ht).2.1.le)
  intro t ht
  refine ⟨S.subset (hU _ ht),?_⟩
  simpa only [mem_ofPred_eq,Function.comp_apply,f.start] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht

theorem converges (hr : Reverses f b) (hb : Euler.Traces b (-F))
    (hc : Continuous F) (hp : S.Progress F) (hz : z ≠ 0) (hs : S.Trapped b z) :
    Tendsto (b.run z) atTop (𝓝 0) := by
  let x := S.X ∘ b.run z
  let D := S.X ∘ F
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt x (-D (b.run z t)) t := by
    simpa [D,x] using S.X.hasFDerivAt.comp_hasDerivAt t (hb z t ht (hs _ ht).1)
  have hk (t : ℝ) (ht : 0 ≤ t) := S.positive (hs _ ht).2 (hr.symm.nonzero hz ht (hs _ ht).1)
  have hm : AntitoneOn x (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t h => (hd t h).continuousAt.continuousWithinAt)
      (fun t h => (hd t (interior_subset h)).hasDerivWithinAt) ?_
    exact fun t h => neg_nonpos.mpr (hp _ (hs _ (interior_subset h)).2 (hk _ (interior_subset h))).le
  have hx : Tendsto x atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hsmall : ∃ t : ℝ, 0 ≤ t ∧ x t < ε := by
      by_contra! h
      have ha : IsCompact (S.K ∩ {y | ε ≤ S.X y}) :=
        S.compact.inter_right (isClosed_le continuous_const S.X.continuous)
      refine impossible (u := b.run z) (v := -x) (B := 0) ha (S.X.continuous.comp hc)
        (fun y hy => hp y hy.1 (hε.trans_le hy.2)) (fun _ ht => ⟨(hs _ ht).2,h _ ht⟩)
        ?_ (fun t ht => neg_nonpos.mpr (hk t ht).le)
      intro t ht
      simpa [D] using (hd t ht).neg
    obtain ⟨t,ht,he⟩ := hsmall
    refine ⟨t,fun u hu => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_pos (show 0 < x u from hk _ (ht.trans hu))]
    exact (hm (mem_Ici.mpr ht) (mem_Ici.mpr (ht.trans hu)) hu).trans_lt he
  refine S.compact.tendsto_nhds_of_unique_mapClusterPt
    ((eventually_ge_atTop 0).mono fun _ ht => (hs _ ht).2) ?_
  intro y hy hacc
  apply S.tip y _ hy.2.2
  by_contra hn
  have hpos := hy.1.lt_of_ne (Ne.symm hn)
  have hh := hacc.frequently ((isOpen_lt continuous_const S.X.continuous).mem_nhds
    (show S.X y / 2 < S.X y from half_lt_self hpos))
  exact hh (hx.eventually (gt_mem_nhds (half_pos hpos)) |>.mono fun _ ht => not_lt.mpr (le_of_lt ht))


/-- When the transverse faces point inward in reverse time, every
interior point starts a trapped backward arc. -/
theorem backward (hr : Reverses f b) (hb : Euler.Traces b (-F))
    (hp : S.Progress F) (hi : S.Inward (-F)) (hz : z ∈ S.U) : S.Trapped b z := by
  have stay (t : ℝ) (ht : 0 ≤ t) (hl : b.live z t) : b.run z t ∈ S.K := by
    apply S.subset
    by_contra hn
    obtain ⟨s,hs,hcap,_,hd⟩ := S.first_exit hr.symm hb hi hz ht hl hn
    have hpos : 0 < S.X (F (b.run z s)) := hp _ hcap.1 (S.pos.trans_eq hcap.2.symm)
    rw [Pi.neg_apply,map_neg] at hd
    exact hpos.not_ge (neg_nonneg.mp hd)
  obtain ⟨R,hR⟩ := S.compact.isBounded.exists_norm_le
  have hl := b.continuation z R (fun t ht h => hR _ (stay _ ht h))
  exact fun t ht => ⟨hl _ ht,stay _ ht (hl _ ht)⟩

/-- Compactness of the cap replaces the limit of a sequence of exit
points. If every point leaves the strip in reverse time, a finite list
of exit times works on the cap. -/
private theorem escape_times (h : ¬ ∃ z ∈ S.cap, S.Trapped b z) :
    ∃ times : Finset ℝ, ∀ z ∈ S.cap, ∃ t ∈ times, 0 ≤ t ∧ b.live z t ∧ b.run z t ∉ S.K := by
  let A (t : ℝ) := {z | 0 ≤ t ∧ b.live z t ∧ b.run z t ∉ S.K}
  have hK : IsClosed S.K := S.compact.isClosed
  have ho (t : ℝ) : IsOpen (A t) := by
    by_cases ht : 0 ≤ t
    · have hV : IsOpen {p : E × ℝ | b.live p.1 p.2 ∧ b.run p.1 p.2 ∉ S.K} :=
        b.continuous.isOpen_inter_preimage b.domain hK.isOpen_compl
      simpa [A,ht,preimage] using hV.preimage
        (continuous_id.prodMk (continuous_const (y := t)) : Continuous (fun z : E => (z,t)))
    · simp [A,ht]
  have hcov : S.cap ⊆ ⋃ t, A t := by
    intro z hz
    rw [mem_iUnion]
    by_contra hn
    have stay (t : ℝ) (ht : 0 ≤ t) (hl : b.live z t) : b.run z t ∈ S.K :=
      by_contra fun hno => hn ⟨t,ht,hl,hno⟩
    obtain ⟨R,hR⟩ := S.compact.isBounded.exists_norm_le
    have hl := b.continuation z R (fun t ht h => hR _ (stay _ ht h))
    exact h ⟨z,hz,fun t ht => ⟨hl _ ht,stay _ ht (hl _ ht)⟩⟩
  have hcap : IsCompact S.cap :=
    S.compact.inter_right (isClosed_eq S.X.continuous continuous_const)
  obtain ⟨s,hs⟩ := hcap.elim_finite_subcover A ho hcov
  refine ⟨s,fun z hz => ?_⟩
  obtain ⟨t,ht,hz'⟩ := mem_iUnion₂.mp (hs hz)
  exact ⟨t,ht,hz'⟩

/-- With inward forward faces one can still find at least one cap
point whose entire backward semiorbit lies in the strip. -/
theorem forward (hr : Reverses f b) (hf : Euler.Traces f F) (hc : Continuous F)
    (hp : S.Progress F) (hi : S.Inward F) : ∃ z ∈ S.cap, S.Trapped b z := by
  by_contra hn
  obtain ⟨s,hs⟩ := S.escape_times hn
  obtain ⟨T,hT⟩ := s.finite_toSet.bddAbove
  obtain ⟨ε,hε,hsmall⟩ := Metric.eventually_nhds_iff.mp
    (S.X.continuous.continuousAt.eventually (gt_mem_nhds (by
      simpa only [map_zero] using S.pos : S.X 0 < S.δ)))
  obtain ⟨δ,hδ,hshort⟩ := f.small_for_finite_time T hε
  obtain ⟨z,hz,hU⟩ := S.starts δ hδ
  obtain ⟨u,hu,hl,hcap,hprev⟩ := S.reaches hr hf hc hp hi hU
  have hbig : T < u := by
    by_contra! h
    have hlt : dist (f.run z u) 0 < ε := by
      rw [dist_zero_right]
      exact (hshort z hz u ⟨hu,h⟩).2
    exact (hsmall hlt).ne hcap.2
  obtain ⟨t,ht,ht0,_,ht'⟩ := hs _ hcap
  have htu := (hT ht).trans hbig.le
  rw [hr.backward_from hl ⟨ht0,htu⟩] at ht'
  exact ht' (hprev _ ⟨sub_nonneg.mpr htu,sub_le_self _ ht0⟩)

end Strip
end Plane.Departure
