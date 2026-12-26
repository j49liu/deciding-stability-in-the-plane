import Plane.SectorClock
import Plane.SectorWinding
import Plane.SectorCover

/-!
# An instability criterion for sectors

The original field can vanish on either boundary of a sector. For the
reverse divided flow, accessibility expresses approximation from that
sector on every finite interval. An instability witness with this
property exists exactly when the original equilibrium is unstable.
-/
noncomputable section
namespace Plane.Sector
open Evolution Set Filter Topology Metric

structure Piece (F : ℂ → ℂ) (R : ℝ) where
  S : Set ℂ
  b : Evolution ℂ
  side : Side b S R
  c : ℂ → ℝ
  continuous : ContinuousOn c S
  pos : ∀ z ∈ S, 0 < c z
  speed : ∀ z ∈ S, F z = -(c z • side.B z)
  isOpen : IsOpen S

variable {f d : Evolution ℂ} {F : ℂ → ℂ} {R r : ℝ}

theorem Piece.unstable (P : Piece F R) (hf : f.Solves F) (hl : LocallyLipschitz F)
    (hw : f.ForwardComplete) (h : Tail P.b P.S) : ¬ f.LS := by
  intro hs
  obtain ⟨x,hx,ha,ht,_⟩ := h
  have hh := norm_pos_iff.mpr hx
  obtain ⟨δ,hδ,hd⟩ := hs _ (half_pos hh)
  obtain ⟨T,hT,he⟩ := ((eventually_ge_atTop (0:ℝ)).and (ht.small hδ)).exists
  have h₁ : ∀ᶠ y in 𝓝 x, ‖x‖/2 < ‖y‖ :=
    (continuous_norm.tendsto x).eventually (lt_mem_nhds (half_lt_self hh))
  have h₂ : ∀ᶠ y in 𝓝 x, ‖P.b.run y T‖ < δ :=
    ((continuous_time P.side.complete hT).norm.tendsto x).eventually (gt_mem_nhds he)
  obtain ⟨y,hy,hy₁,hy₂⟩ := ((mem_closure_iff_frequently.mp (ha _ hT)).and_eventually
    (h₁.and h₂)).exists
  obtain ⟨u,hu,hu',_⟩ := (segment_iff hf P.side.solves P.side.lip P.continuous P.pos
    P.speed P.side.complete hl hw (P.b.run y T) y).mpr ⟨T,hT,rfl,hy⟩
  have hv := (hd _ hy₂ _ hu).2
  rw [hu'] at hv
  exact (not_lt_of_ge hy₁.le) hv

theorem Piece.reverse (P : Piece F R) (hf : f.Solves F) {x : ℂ} {T : ℝ}
    (ht : 0 ≤ T) (hw : f.live x T) (hs : ∀ t ∈ Icc 0 T, f.run x t ∈ P.S)
    (hr : ∀ t ∈ Icc 0 T, ‖f.run x t‖ ≤ r) :
    ∃ u : ℝ, 0 ≤ u ∧ f.run x T ∈ Tracks P.b (P.S ∩ closedBall 0 r) u ∧
      P.b.run (f.run x T) u = x := by
  have hc : ContinuousOn P.c (P.S ∩ closedBall 0 r) := P.continuous.mono inter_subset_left
  obtain ⟨u,h₁,h₂,h₃⟩ := reverse_segment hf P.side.solves P.side.lip hc
    (fun z h => P.pos z h.1) (fun z h => P.speed z h.1) P.side.complete ht hw
    (fun t h => ⟨hs t h,mem_closedBall_zero_iff.mpr (hr t h)⟩)
  exact ⟨u,h₁,h₃,h₂⟩

variable {ι : Type} [Finite ι]
/-- No lower bound on the speed is required up to a boundary. -/
theorem unstable_iff (P : ι → Piece F R) (hR : 0 < R)
    (hd : Pairwise (fun i j => Disjoint (P i).S (P j).S))
    (hc : ∀ z, ‖z‖ < R → F z ≠ 0 → ∃ i, z ∈ (P i).S)
    (hr : f.Reverses d) (hf : f.Solves F) (hl : LocallyLipschitz F)
    (hw : f.ForwardComplete) :
    ¬ f.LS ↔ ∃ i, Tail (P i).b (P i).S := by
  refine ⟨fun hn => ?_, fun ⟨i,h⟩ => (P i).unstable hf hl hw h⟩
  by_contra! h
  apply hn
  intro ε hε
  let r := min ε R / 2
  have h₀ : 0 < r := half_pos (lt_min hε hR)
  have h₁ : r < R := (half_lt_self (lt_min hε hR)).trans_le (min_le_right _ _)
  have h₂ : r ≤ ε := (half_lt_self (lt_min hε hR)).le.trans (min_le_left _ _)
  have ha : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, ∀ y, ‖y‖ = r → ∀ u : ℝ, 0 ≤ u →
      y ∈ Tracks (P i).b ((P i).S ∩ closedBall 0 r) u → δ ≤ ‖(P i).b.run y u‖ := by
    apply eventually_all.mpr
    intro i
    have hh : ¬ Reaches (P i).b (P i).S r := fun hp => h i ((P i).side.tail h₀ h₁ hp)
    unfold Reaches at hh
    push Not at hh
    obtain ⟨a,ha,hb⟩ := hh
    filter_upwards [Ioo_mem_nhdsGT ha] with δ hδ y hy u hu hv
    exact hδ.2.le.trans (hb y hy u hu hv)
  obtain ⟨δ,hδ,hδ'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT h₀)).and ha).exists
  refine ⟨δ,hδ.1,fun x hx T ht => ⟨hw _ _ ht,?_⟩⟩
  by_contra! hb
  obtain ⟨s,hs,he,hs'⟩ := first_exit (hx.trans hδ.2) ht (hw _ _ ht) (h₂.trans hb)
  have hne : f.run x s ≠ x := fun h => (hx.trans hδ.2).ne (h ▸ he)
  obtain ⟨i,hi⟩ := arc_cover (fun i => (P i).S) (fun i => (P i).isOpen) hd hc hr hf hl hw
    hs.1 (fun t hp => (hs' t hp).trans_lt h₁) hne
  obtain ⟨u,hu,hv,hg⟩ := (P i).reverse hf hs.1 (hw _ _ hs.1) hi hs'
  have hbound := hδ' i _ he u hu hv
  rw [hg] at hbound
  exact (not_lt_of_ge hbound) hx

end Plane.Sector
