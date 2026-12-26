import Plane.SlitDetect

/-!
# Time enclosures for the first hit

Every rational certificate brackets the first-hit time. Conversely,
one can make the time bracket arbitrarily short while keeping a
single certificate valid on a neighborhood of the input radius.
-/

noncomputable section
namespace Plane.Slit.Clock
open Set Filter Topology Evolution Scalar Numeric
open scoped ComplexConjugate

def Valid (f : Evolution ℂ) (F : ℂ → ℂ) (v : ℂ) (r : ℝ) (q : Triple) :=
  Cert f F v r (fun _ => True) (early q) (left q) (right q)

variable {f : Evolution ℂ} {F : ℂ → ℂ} {v : ℂ} {r T y ε : ℝ} {q : Triple}

theorem bound (D : Data f F v r T y) (hd : f.Solves F) (h : Valid f F v r q) :
    T ∈ Icc (left q) (right q) := by
  obtain ⟨hl,hm,hb,h₁,h₂⟩ := h
  obtain ⟨t,ht,s,hs,_,he⟩ := hb.root D.unit hd
  have hu : T ≤ right q := le_trans (le_of_not_gt fun h =>
    D.first t ⟨hb.2.1.trans_le ht.1,h⟩ s hs he) ht.2
  have hz : side v (f.run (pt v r) T) = 0 := by rw [D.hit,(coordinates D.unit _).2]
  have hp : proj v (f.run (pt v r) T) = y := by rw [D.hit,(coordinates D.unit _).1]
  refine ⟨?_,hu⟩
  by_contra! ht'
  rcases le_total (early q) T with h|h
  · exact ((h₂ T ⟨h,ht'.le⟩).2.resolve_left (not_not.mpr hz)).not_ge (hp.symm ▸ D.target.le)
  have hc : ContinuousOn (fun t => side v (f.run (pt v r) t)) (Icc 0 (early q)) :=
    fun t ht => (side_deriv hd ht.1 (h₁ t ht).1).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (fun t => side v (f.run (pt v r) t)) (Icc 0 (early q)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    intro t ht
    have ht' := interior_subset ht
    rw [(side_deriv (v := v) hd ht'.1 (h₁ _ ht').1).deriv]
    exact (h₁ _ ht').2
  have hb' := hmono (left_mem_Icc.mpr hl.le) ⟨D.pos.le,h⟩ D.pos
  dsimp only at hb'
  rw [f.start,(coordinates D.unit _).2,hz] at hb'
  exact lt_irrefl _ hb'

private theorem uniform {z : ℂ} {l m : ℝ} {A : ℂ → Prop}
    (ho : IsOpen {w | A w})
    (h : ∀ t ∈ Icc l m, f.live z t ∧ A (f.run z t)) :
    ∀ᶠ x in 𝓝 z, ∀ t ∈ Icc l m, f.live x t ∧ A (f.run x t) := by
  have hh : IsOpen {p : ℂ × ℝ | f.live p.1 p.2 ∧ A (f.run p.1 p.2)} :=
    f.continuous.isOpen_inter_preimage f.domain ho
  exact (Cycle.compact_open isCompact_Icc hh).eventually_mem h

theorem short (D : Data f F v r T y) (hc : Continuous F) (hd : f.Solves F) (hε : 0 < ε) :
    ∃ q : Triple, right q - left q < ε ∧ ∀ᶠ s in 𝓝 r, Valid f F v s q := by
  let z := pt v r
  obtain ⟨m₀,u,hm₀,hu,hu',ha⟩ := arrival_in D hd (G := fun _ => True)
    (Eventually.of_forall fun _ => trivial) (B := fun t => t < T+ε/2)
    (gt_mem_nhds (by linarith : T < T+ε/2))
  have hs := side_change (v := v) hd D.pos.le D.live
    (by rw [D.hit,(coordinates D.unit y).2]) (by rw [D.hit];exact D.arrive)
  obtain ⟨a,b,ht,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨m,h₁,hm⟩ := exists_rat_btwn
    (max_lt (max_lt hm₀ ht.1) (show T-ε/2 < T by linarith))
  obtain ⟨⟨hm₀m,ham⟩,hm'⟩ := (max_lt_iff.mp h₁).imp_left max_lt_iff.mp
  have hneg : side v (f.run z m) < 0 :=
    (hsub (show (m:ℝ) ∈ Ioo a b from ⟨ham,hm.trans ht.2⟩)).1 hm
  have hmp := ha.self_of_nhds.2.1.trans hm₀m
  have hs' : 0 < Cycle.speed F v (f.run z 0) := by rw [f.start]; exact D.depart
  have hspeed : Continuous (Cycle.speed F v) := by unfold Cycle.speed;fun_prop
  have ht' := (hspeed.continuousAt.comp (hd z 0 le_rfl (f.initial z)).continuousAt).tendsto
  obtain ⟨c,d,hcd,h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht'.eventually (lt_mem_nhds hs'))
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (lt_min hcd.2 hmp)
  obtain ⟨hld,hlm⟩ := lt_min_iff.mp hl'
  have hdep : ∀ᶠ x in 𝓝 z, ∀ t ∈ Icc (0:ℝ) l,
      f.live x t ∧ 0 < Cycle.speed F v (f.run x t) := by
    apply uniform (A := fun w => 0 < Cycle.speed F v w) (isOpen_lt continuous_const hspeed)
    intro t ht
    exact ⟨live_mono D.live ⟨ht.1,ht.2.trans (hlm.trans hm).le⟩,
      h' (show t ∈ Ioo c d from ⟨hcd.1.trans_le ht.1,ht.2.trans_lt hld⟩)⟩
  have hside : Continuous (side v) := by unfold side;fun_prop
  have hproj : Continuous (proj v) := by unfold proj;fun_prop
  have hmid : ∀ᶠ x in 𝓝 z, ∀ t ∈ Icc (l:ℝ) m, f.live x t ∧
      (side v (f.run x t) ≠ 0 ∨ proj v (f.run x t) < 0) := by
    apply uniform (A := fun w => side v w ≠ 0 ∨ proj v w < 0)
      ((isOpen_ne_fun hside continuous_const).union (isOpen_lt hproj continuous_const))
    intro t ht
    have ht₁ := hl.trans_le ht.1
    have ht₂ := ht.2.trans_lt hm
    refine ⟨live_mono D.live ⟨ht₁.le,ht₂.le⟩,or_iff_not_imp_left.mpr ?_⟩
    intro hh
    have he := recover D.unit (not_not.mp hh)
    rcases lt_trichotomy (proj v (f.run z t)) 0 with hn|hn|hn
    · exact hn
    · have he₀ : f.run z t = 0 := by rw [hn] at he;simpa [pt] using he
      have hd' := f.evolve z t (T-t) ht₁.le (sub_nonneg.mpr ht₂.le)
        (by rw [add_sub_cancel];exact D.live)
      rw [add_sub_cancel,he₀,f.fixed _ (sub_nonneg.mpr ht₂.le)] at hd'
      have hbad := congrArg (proj v) (D.hit.symm.trans hd')
      rw [(coordinates D.unit _).1] at hbad
      exact (D.target.ne' (hbad.trans (by simp [proj]))).elim
    exact (D.first t ⟨ht₁,ht₂⟩ _ hn he).elim
  have hlive : f.live z m := live_mono D.live ⟨hmp.le,hm.le⟩
  have hnegative : ∀ᶠ x in 𝓝 z, side v (f.run x m) < 0 :=
    (hside.continuousAt.comp (continuous_at_time hlive)).tendsto.eventually (gt_mem_nhds hneg)
  let q := (Probe.Window.ofRat l,Probe.Window.ofRat m,Probe.Window.ofRat u)
  have he : early q = l ∧ left q = m ∧ right q = u := by
    simp only [q,early,left,right,← Probe.Window.coe_toRat,Probe.Window.toRat_ofRat,and_self]
  refine ⟨q,by rw [he.2.2,he.2.1];linarith,?_⟩
  have hpt : Tendsto (pt v) (𝓝 r) (𝓝 z) :=
    (show Continuous (pt v) by unfold pt;fun_prop).tendsto r
  filter_upwards [hpt.eventually ha,hpt.eventually hdep,hpt.eventually hmid,
    hpt.eventually hnegative] with s hA hB hC hD
  rw [Valid,he.1,he.2.1,he.2.2]
  exact ⟨hl,hlm,⟨hm.trans hu,hmp,hD,hA.2.2.2.1,fun t ht =>
    hA.2.2.2.2 t ⟨hm₀m.le.trans ht.1,ht.2⟩⟩,hB,hC⟩

end Plane.Slit.Clock
