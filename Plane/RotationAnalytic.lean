import Plane.RotationPassage

/-! # Analytic one-turn displacement at the origin -/

noncomputable section
namespace Plane.Return.Rotation
open Filter Set Topology Metric Real
open Plane.Cutoff (spin spin_norm spin_return)
open Focus.Disk

/-- Local initial data suffice for holomorphic dependence along the zero arc. -/
lemma along_zero {g : XY → ℂ} {X : ℝ → ℝ → ℂ}
    (hd : ∀ y ≥ 0, ∀ t ∈ Icc 0 (2*π), HasDerivAt (X y) (timeSlice g t (X y t)) t)
    (hg : ∀ t : ℝ, AnalyticAt ℂ g (t,0)) (hx : ∀ t, X 0 t = 0)
    (hs : ∀ᶠ y : ℝ in 𝓝[≥] 0, X y 0 = ↑y) : GermAt (fun y => X y (2*π)) 0 := by
  let Good (t : ℝ) := GermAt (fun y => X y t) 0
  let I := Icc 0 (2*π)
  have hw (τ : I) : ∃ W : Set I, IsOpen W ∧ τ ∈ W ∧
      ∀ a ∈ W, ∀ s ∈ W, a ≤ s → Good a → Good s := by
    obtain ⟨ε,hε,r,d,L,K,hd',hbox⟩ := tube (hg τ)
    refine ⟨{t | t.val ∈ ball τ.val ε},isOpen_ball.preimage continuous_subtype_val,
      mem_ball_self hε,fun a ha s hs has => ?_⟩
    exact advance (F := X) (hbox _ _ has ha hs) le_rfl (fun y hy t ht =>
      hd y hy t (Icc_subset_Icc a.property.1 s.property.2 ht)) (by rw [hx]; exact mem_ball_self hd')
  choose W hop hmem hstep using hw
  obtain ⟨t,h0,hm,⟨N,hN⟩,hpart⟩ := exists_monotone_Icc_subset_open_cover_Icc two_pi_pos.le hop
    (fun x _ => mem_iUnion.mpr ⟨x,hmem x⟩)
  have hgood (n : ℕ) : Good (t n) := by
    induction n with
    | zero =>
      rw [h0]
      exact ⟨id,analyticAt_id,hs.mono fun _ he => he.symm⟩
    | succ n ih =>
      obtain ⟨i,hi⟩ := hpart n
      have hn := hm (Nat.le_succ n)
      exact hstep i _ (hi (left_mem_Icc.mpr hn)) _ (hi (right_mem_Icc.mpr hn)) hn ih
  exact hN N le_rfl ▸ hgood N

variable {F : ℂ → ℂ}

structure Hit (h : Field F) (r y T : ℝ) : Prop where
  radius : 0 < y
  bounds : T ∈ Icc π (4*π)
  live : (flow h).live r T
  value : (flow h).run r T = ↑y
  first : ∀ t ∈ Ioo 0 T, ∀ u > 0, (flow h).run r t ≠ ↑(u:ℝ)

structure MapData (h : Field F) where
  P : ℝ → ℝ
  time : ℝ → ℝ
  zero : P 0 = 0
  analytic : AnalyticAt ℝ P 0
  near : Near (fun r => Hit h r (P r) (time r))

theorem Field.analytic_map (h : Field F) : Nonempty (MapData h) := by
  classical
  obtain ⟨g,hg,ε,hε,he⟩ := Polar.equation h
  obtain ⟨d,hd,harcs⟩ := h.arcs ε hε
  have hs (r : ℝ) (hr : r ∈ Ioo 0 d) :
      ∃ (Y : ℝ → ℝ) (T : ℝ), Y 0 = r ∧ Hit h r (Y (2*π)) T ∧
        ∀ t ∈ Icc 0 (2*π), 0 < Y t ∧ Y t < ε ∧ HasDerivAt Y (rate F t (Y t)) t := by
    have hn : ‖(r:ℂ)‖ = r := by simp [abs_of_pos hr.1]
    obtain ⟨hb,⟨v⟩⟩ := harcs r (hn.symm ▸ hr.1) (by rw [hn];exact hr.2)
    have hv := v.bounds
    have hT : v.θ.symm (2*π) ∈ Icc 0 (4*π) := ⟨pi_pos.le.trans hv.1,hv.2⟩
    refine ⟨v.R,v.θ.symm (2*π),?_,⟨v.pos_R hr.1 _,hv,(hb _ hT).1,?_,
      fun _ ht _ hu => v.reject hr.1 ht hu⟩,fun t ht => ⟨v.pos_R hr.1 _,?_,v.derivative ht⟩⟩
    · have hu := v.direction (left_mem_Icc.mpr two_pi_pos.le)
      simpa [v.clock_zero,(flow h).start,spin] using hu.symm
    · rw [v.direction (right_mem_Icc.mpr two_pi_pos.le),spin_return]
    · have hu := (hb _ (v.within ht)).2.1
      rwa [v.direction ht,spin_norm (v.pos_R hr.1 t).le] at hu
  choose Y T hY hT hV using hs
  let X (r t : ℝ) : ℂ := if hr : r ∈ Ioo 0 d then Y r hr t else 0
  have hx : ∀ t, X 0 t = 0 := by simp [X]
  have hs' : ∀ᶠ r : ℝ in 𝓝[≥] 0, X r 0 = ↑r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
      with r hr hr'
    rcases (show 0 ≤ r from hr).eq_or_lt with rfl|hp
    · simp [hx]
    · simp only [X,dite_eq_left (show r ∈ Ioo 0 d from ⟨hp,hr'⟩),hY]
  have hd' (r : ℝ) (_ : 0 ≤ r) (t : ℝ) (ht : t ∈ Icc 0 (2*π)) :
      HasDerivAt (X r) (timeSlice g t (X r t)) t := by
    by_cases hr : r ∈ Ioo 0 d
    · obtain ⟨hy,hy',hy''⟩ := hV r hr t ht
      simp only [X,dite_eq_left hr,timeSlice,he _ ⟨hy.le,hy'⟩]
      exact hy''.ofReal_comp
    · have hz : g (t,0) = 0 := by simpa [rate] using he 0 ⟨le_rfl,hε⟩ t
      simp only [X,dite_eq_right hr,timeSlice,hz]
      exact hasDerivAt_const _ _
  obtain ⟨q,hq,hq'⟩ := along_zero hd' hg hx hs'
  refine ⟨⟨fun r => (q r).re,fun r => if hr : r ∈ Ioo 0 d then T r hr else 0,
    by rw [hq'.self_of_nhdsWithin (mem_Ici.mpr le_rfl)];simp [hx],real_part hq,near_iff.mpr ?_⟩⟩
  filter_upwards [hq'.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),Ioo_mem_nhdsGT hd]
    with r hr hr'
  simpa only [hr,X,dite_eq_left hr',Complex.ofReal_re] using hT r hr'

end Plane.Return.Rotation
