import Plane.CycleDefs

/-! # Strict window tests persist under perturbations of the line -/

noncomputable section
namespace Plane.Cycle
open Set Filter Topology Evolution
open scoped ComplexConjugate

lemma compact_open {X : Type*} [TopologicalSpace X] {P : X → ℝ → Prop} {K : Set ℝ}
    (hK : IsCompact K) (hp : IsOpen {w : X × ℝ | P w.1 w.2}) :
    IsOpen {x | ∀ t ∈ K, P x t} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hh : {x} ×ˢ K ⊆ {w : X × ℝ | P w.1 w.2} := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    exact (show y = x from hy).symm ▸ hx _ ht
  obtain ⟨V,W,hV,_,hxV,hW,hsub⟩ := generalized_tube_lemma isCompact_singleton hK hp hh
  exact mem_of_superset (hV.mem_nhds (hxV (mem_singleton _)))
    fun y hy t ht => hsub (show (y,t) ∈ V ×ˢ W from ⟨hy,hW ht⟩)

theorem dense : DenseRange decode := by
  have h := Complex.equivRealProdCLM.symm.surjective.denseRange.comp
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast) Complex.equivRealProdCLM.symm.continuous
  exact h.prodMap h

lemma move_cont : Continuous (fun w : Line × ℝ => move w.1 w.2) := by
  unfold move; fun_prop

lemma move_const (r : ℝ) : Continuous (fun l => move l r) :=
  move_cont.comp (continuous_id.prodMk continuous_const)

lemma moving (l : Line) : Continuous (move l) :=
  move_cont.comp (continuous_const.prodMk continuous_id)

variable {f : Evolution ℂ} {F : ℂ → ℂ} {U : Set ℂ} {a b p q : ℝ} {l : Line}

def domain (f : Evolution ℂ) := {w : Line × ℝ | f.live w.1.1 w.2}

lemma open_domain : IsOpen (domain f) :=
  f.domain.preimage ((continuous_fst.fst).prodMk continuous_snd)

lemma cont_run : ContinuousOn (fun w : Line × ℝ => f.run w.1.1 w.2) (domain f) :=
  f.continuous.comp ((continuous_fst.fst).prodMk continuous_snd).continuousOn
    (fun _ h => h)

lemma cont_effect : ContinuousOn (fun w : Line × ℝ => effect f w.1 w.2) (domain f) :=
  (cont_run.sub continuous_fst.fst.continuousOn).mul
    (Complex.conjCLE.continuous.comp continuous_fst.snd).continuousOn

lemma cont_H : ContinuousOn (fun w : Line × ℝ => H f w.1 w.2) (domain f) :=
  Complex.continuous_im.comp_continuousOn cont_effect

lemma cont_D : ContinuousOn (fun w : Line × ℝ => D f w.1 w.2) (domain f) :=
  Complex.continuous_re.comp_continuousOn cont_effect

theorem open_shift (i : Bool) : IsOpen {l | Shift f a b i l} := by
  have hn : IsOpen {w : Line × ℝ | f.live w.1.1 w.2 ∧ H f w.1 w.2 ≠ 0} :=
    cont_H.isOpen_inter_preimage open_domain isClosed_singleton.isOpen_compl
  apply compact_open isCompact_Icc
  cases i
  · have hd : IsOpen {w : Line × ℝ | f.live w.1.1 w.2 ∧ D f w.1 w.2 < 0} :=
      cont_D.isOpen_inter_preimage open_domain isOpen_Iio
    simpa [ofPred_or,and_or_left] using hn.union hd
  · have hd : IsOpen {w : Line × ℝ | f.live w.1.1 w.2 ∧ 0 < D f w.1 w.2} :=
      cont_D.isOpen_inter_preimage open_domain isOpen_Ioi
    simpa [ofPred_or,and_or_left] using hn.union hd

lemma cont_speed (hc : Continuous F) :
    ContinuousOn (fun w : Line × ℝ => speed F w.1.2 (f.run w.1.1 w.2)) (domain f) :=
  Complex.continuous_im.comp_continuousOn
    ((hc.comp_continuousOn cont_run).mul
      (Complex.conjCLE.continuous.comp continuous_fst.snd).continuousOn)

theorem open_window (hc : Continuous F) (hu : IsOpen U) :
    IsOpen {l | Window f F U a b l} := by
  have ha : IsOpen {l : Line | ∀ t ∈ Icc 0 b, f.live l.1 t ∧ f.run l.1 t ∈ U} :=
    compact_open isCompact_Icc (cont_run.isOpen_inter_preimage open_domain hu)
  have hs : IsOpen {l : Line | ∀ t ∈ Icc a b, f.live l.1 t ∧ 0 < speed F l.2 (f.run l.1 t)} :=
    compact_open isCompact_Icc ((cont_speed hc).isOpen_inter_preimage open_domain isOpen_Ioi)
  refine isOpen_iff_mem_nhds.mpr ?_
  intro l h
  change Window f F U a b l at h
  have hx (t : ℝ) (ht : t ∈ Icc a b) := (h.arc t ⟨h.pos.le.trans ht.1,ht.2⟩).1
  have hv (t : ℝ) (ht : t ∈ Icc a b) : ContinuousAt (fun m => H f m t) l :=
    (cont_H.continuousAt (open_domain.mem_nhds (show (l,t) ∈ domain f from hx t ht))).comp (f := fun m => (m,t))
      (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [ha.mem_nhds h.arc,hs.mem_nhds (show ∀ t ∈ Icc a b,
      f.live l.1 t ∧ 0 < speed F l.2 (f.run l.1 t) from
      fun t ht => ⟨hx _ ht,h.normal _ ht⟩),
    continuous_fst.continuousAt.eventually_ne h.base,
    continuous_snd.continuousAt.eventually_ne h.direction,
    (hv a (left_mem_Icc.mpr h.order.le)).tendsto.eventually (gt_mem_nhds h.start),
    (hv b (right_mem_Icc.mpr h.order.le)).tendsto.eventually (lt_mem_nhds h.stop)]
    with m hma hms hb hd hlo hhi
  exact ⟨h.pos,h.order,hb,hd,hma,hlo,hhi,fun t ht => (hms t ht).2⟩

theorem open_test (hc : Continuous F) (hu : IsOpen U) :
    IsOpen {l | Test f F U a b p q l} := by
  have hw : IsOpen {l | ∀ r ∈ uIcc p q, Window f F U a b (move l r)} :=
    compact_open isCompact_uIcc ((open_window hc hu).preimage move_cont)
  refine isOpen_iff_mem_nhds.mpr ?_
  intro l hl
  change Test f F U a b p q l at hl
  filter_upwards [hw.mem_nhds hl.window,
    ((open_shift false).preimage (move_const p)).mem_nhds hl.left,
    ((open_shift true).preimage (move_const q)).mem_nhds hl.right]
    with m hm hp hq
  exact ⟨hm,hp,hq⟩

theorem Test.rational (h : Test f F U a b p q l) (hc : Continuous F) (hu : IsOpen U) :
    ∃ m : RationalLine, Test f F U a b p q (decode m) :=
  dense.exists_mem_open (open_test hc hu) ⟨_,h⟩

end Plane.Cycle
