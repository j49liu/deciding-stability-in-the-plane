import Plane.RotationInverse

/-! # From one-turn displacement to stability and centers -/

noncomputable section
namespace Plane.Return.Rotation
open Filter Set Topology Metric Real
open scoped ComplexConjugate

variable {F : ℂ → ℂ} {h : Field F}

theorem MapData.section_exists (m : MapData h) :
    ∃ a : ℝ, ∃ S : Section (flow h) m.P a,
      S.ray = Complex.ofReal ∧ S.First ∧ AnalyticOnNhd ℝ m.P (Ico 0 a) := by
  obtain ⟨n⟩ := h.reflected.analytic_map
  have ha' : Near (fun r => AnalyticAt ℝ m.P r) :=
    near_iff.mpr (m.analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds)
  obtain ⟨a,ha,hh⟩ := m.near.and ((m.inverse n rfl).and ha')
  have hi : AnalyticOnNhd ℝ m.P (Ico 0 a) := by
    intro x hx
    rcases hx.1.eq_or_lt with he|hp
    · rw [← he]; exact m.analytic
    exact (hh x ⟨hp,hx.2⟩).2.2
  have hg : Germ m.P a := by
    refine ⟨ha,fun r hr => (hh r hr).1.radius,?_,
      hi.continuousOn.mono Ioo_subset_Ico_self⟩
    intro x hx y hy hxy
    by_contra! hbad
    have hc := hi.continuousOn.mono
      (show Icc 0 x ⊆ Ico 0 a from fun z hz => ⟨hz.1,hz.2.trans_lt hx.2⟩)
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc hx.1.le hc (show m.P y ∈ _ from
      ⟨by rw [m.zero];exact (hh y hy).1.radius.le,hbad⟩)
    have hz' : z ∈ Ioo 0 a := by
      rcases hz.1.eq_or_lt with ht|ht
      · rw [← ht,m.zero] at he
        exact ((hh y hy).1.radius.ne he).elim
      exact ⟨ht,hz.2.trans_lt hx.2⟩
    have heq : z = y := by rw [← (hh z hz').2.1,he,(hh y hy).2.1]
    exact not_le.mpr hxy (heq ▸ hz.2)
  have harcs (ε : ℝ) (hε : 0 < ε) :
      ∃ d > (0:ℝ), ∀ r ∈ Ioo 0 d, ∀ t ∈ Icc 0 (m.time r),
        (flow h).live r t ∧ ‖(flow h).run r t‖ < ε := by
    obtain ⟨d,hd,hs⟩ := (flow h).small_for_finite_time (4*π) hε
    refine ⟨min a d,lt_min ha hd,fun r hr t ht => ?_⟩
    obtain ⟨hra,hrd⟩ := lt_min_iff.mp hr.2
    exact hs r (by simpa [abs_of_pos hr.1] using hrd)
      t ⟨ht.1,ht.2.trans (hh r ⟨hr.1,hra⟩).1.bounds.2⟩
  have hfirst (ε : ℝ) (hε : 0 < ε) :
      ∃ d > (0:ℝ), ∀ x : ℂ, 0 < ‖x‖ → ‖x‖ < d →
        ∃ t : ℝ, 0 ≤ t ∧ (∀ s ∈ Icc 0 t, (flow h).live x s ∧ ‖(flow h).run x s‖ < ε) ∧
          ∃ y ∈ Ioo 0 ε, (flow h).run x t = (y:ℂ) := by
    obtain ⟨d,hd,hs⟩ := h.arcs ε hε
    refine ⟨d,hd,fun x hx hx' => ?_⟩
    obtain ⟨hb,⟨v⟩⟩ := hs x hx hx'
    obtain ⟨t,ht,he⟩ := v.hits
    refine ⟨t,ht.1,fun s hs => ?_,_,⟨norm_pos_iff.mpr (hb _ ht).2.2,(hb _ ht).2.1⟩,he⟩
    obtain ⟨hl,hu,_⟩ := hb s ⟨hs.1,hs.2.trans ht.2⟩
    exact ⟨hl,hu⟩
  exact ⟨a,⟨hg,Complex.ofReal,fun r hr => by simp [abs_of_pos hr],m.time,
    ⟨π,pi_pos,fun r hr => (hh r hr).1.bounds.1⟩,
    fun r hr => ⟨(hh r hr).1.live,(hh r hr).1.value⟩,harcs,hfirst⟩,
    rfl,fun r hr => (hh r hr).1.first,hi⟩

def Center (f : Evolution ℂ) : Prop :=
  ∃ δ > (0:ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < δ → f.Returns z

theorem center_of_near {P : ℝ → ℝ} {a : ℝ} (S : Section (flow h) P a)
    (hn : Near fun r => P r = r) : Center (flow h) := by
  obtain ⟨d,hd,he⟩ := hn
  obtain ⟨δ,hδ,hh⟩ := S.first _ (lt_min S.germ.radius hd)
  refine ⟨δ,hδ,fun z hz hz' => ?_⟩
  obtain ⟨t,ht,hl,r,hr,hr'⟩ := hh z hz hz'
  have ht' := (hl _ (right_mem_Icc.mpr ht)).1
  obtain ⟨hra,hrd⟩ := lt_min_iff.mp hr.2
  obtain ⟨w,hw,hw',hw''⟩ := S.periodic_of_fixed (r := r)
    ⟨⟨hr.1,hra⟩,he r ⟨hr.1,hrd⟩⟩
  rw [← hr'] at hw' hw''
  have hsum := ((flow h).existence z t w ht hw.le).mpr ⟨ht',hw'⟩
  exact (LocalFlow.reverses_lip h.lip h.zero).returns_of_twice ht
    (lt_add_of_pos_right t hw) hsum (((flow h).evolve _ _ _ ht hw.le hsum |>.trans hw'').symm)

theorem Center.not_las {f : Evolution ℂ} (hc : Center f) : ¬ f.LAS := by
  rintro ⟨_,δ,hδ,h⟩
  obtain ⟨d,hd,hp⟩ := hc
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hδ hd)
  obtain ⟨hrδ,hrd⟩ := lt_min_iff.mp hr'
  have hn : ‖(r:ℂ)‖ = r := by simp [abs_of_pos hr]
  exact (hp r (by rw [hn];exact hr) (by rw [hn];exact hrd)).not_attracted
    (Complex.ofReal_ne_zero.mpr hr.ne') (h r (by rw [hn];exact hrδ))

theorem Center.reflected (hc : Center (flow h)) : Center (flow h.reflected) := by
  obtain ⟨d,hd,hp⟩ := hc
  refine ⟨d,hd,fun z hz hz' => ?_⟩
  simpa using reflect_periodic (hp (conj z) (by simpa using hz) (by simpa using hz'))

/-- The first return is analytic at zero. Its identity alternative, the
two reflection tests, and periodicity in a punctured disk agree. -/
theorem Field.returns (h : Field F) :
    ∃ (P : ℝ → ℝ) (a : ℝ),
      Nonempty (Section (LocalFlow.evolution_lip h.lip h.zero) P a) ∧
      AnalyticAt ℝ P 0 ∧
      ((Near fun r => P r = r) ↔ ODE.LS F ∧ ODE.LS (reflect F)) ∧
      ((Near fun r => P r = r) ↔ ¬ODE.LAS F ∧ ¬ODE.LAS (reflect F)) ∧
      P 0 = 0 ∧
      ((Near fun r => P r = r) ↔
        ∃ δ > (0:ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < δ →
          (LocalFlow.evolution_lip h.lip h.zero).Returns z) := by
  obtain ⟨m⟩ := h.analytic_map
  obtain ⟨n⟩ := h.reflected.analytic_map
  obtain ⟨a,S,_,_,ha⟩ := m.section_exists
  obtain ⟨b,T,_,_,_⟩ := n.section_exists
  have alt := center_or_focus S.germ.radius ha
  have hid : (Near fun r => m.P r = r) ↔ ∀ r ∈ Ioo 0 a, m.P r = r := by
    refine ⟨fun hn => alt.resolve_right ?_,fun he => ⟨a,S.germ.radius,he⟩⟩
    exact fun hne => not_often_iff.mpr hne hn.often
  have ht := S.germ.center_tests T.germ alt (n.inverse m (reflect_twice F).symm)
    (m.inverse n rfl) m.limit n.limit
  have hl := LocalFlow.realizes_lip h.lip h.zero
  have hr := LocalFlow.realizes_lip h.reflected.lip h.reflected.zero
  have hl' : ODE.LS F ↔ LS m.P := hl.ls.symm.trans S.ls_iff
  have hr' : ODE.LS (reflect F) ↔ LS n.P := hr.ls.symm.trans T.ls_iff
  have hl'' : ODE.LAS F ↔ LAS m.P := hl.las.symm.trans S.las_iff
  have hr'' : ODE.LAS (reflect F) ↔ LAS n.P := hr.las.symm.trans T.las_iff
  refine ⟨m.P,a,⟨S⟩,m.analytic,by rw [hl',hr'];exact hid.trans ht.1,
    by rw [hl'',hr''];exact hid.trans ht.2,m.zero,⟨center_of_near S,?_⟩⟩
  intro hc
  exact (hid.trans ht.2).mpr
    ⟨fun h₁ => Center.not_las hc (S.las_iff.mpr h₁),
      fun h₂ => (Center.reflected (h := h) hc).not_las (T.las_iff.mpr h₂)⟩

end Plane.Return.Rotation
