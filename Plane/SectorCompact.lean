import Plane.MonodromyTrapped

/-!
# Limiting orbit segments in one complementary sector

The time in this file runs toward the equilibrium. A boundary point
is admissible if its orbit can be approximated, on each finite time
interval, by orbits which stay in the open sector.
-/
noncomputable section
namespace Plane.Sector
open Evolution Filter Set Metric Topology

variable {b f : Evolution ℂ} {S : Set ℂ} {r T : ℝ} {x y : ℂ}

def Tracks (b : Evolution ℂ) (S : Set ℂ) (T : ℝ) : Set ℂ :=
  {x | ∀ t ∈ Icc 0 T, b.run x t ∈ S}

def Accessible (b : Evolution ℂ) (S : Set ℂ) (x : ℂ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → x ∈ closure (Tracks b S T)

def Reaches (b : Evolution ℂ) (S : Set ℂ) (r : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ x, ‖x‖ = r ∧ ∃ T : ℝ, 0 ≤ T ∧
    x ∈ Tracks b (S ∩ closedBall 0 r) T ∧ ‖b.run x T‖ < δ

def Tail (b : Evolution ℂ) (S : Set ℂ) : Prop :=
  ∃ x, x ≠ 0 ∧ Accessible b S x ∧ b.Attracted x ∧ b.HasDirection x

theorem continuous_time (hb : b.ForwardComplete) (ht : 0 ≤ T) :
    Continuous (fun y => b.run y T) :=
  continuous_iff_continuousAt.mpr fun y => continuous_at_time (hb y T ht)

theorem Accessible.stays (h : Accessible b S x) (hb : b.ForwardComplete)
    (ht : 0 ≤ T) : b.run x T ∈ closure S :=
  map_mem_closure (f := fun y => b.run y T) (s := Tracks b S T) (continuous_time hb ht) (h T ht) (fun _ hy => hy T (right_mem_Icc.mpr ht))

theorem Accessible.shift (h : Accessible b S x) (hb : b.ForwardComplete)
    (ht : 0 ≤ T) : Accessible b S (b.run x T) := by
  intro u hu
  apply map_mem_closure (continuous_time hb ht) (h (T+u) (add_nonneg ht hu))
  intro y hy t hs
  rw [← b.evolve y T t ht hs.1 (hb _ _ (add_nonneg ht hs.1))]
  exact hy _ ⟨add_nonneg ht hs.1,add_le_add_right hs.2 _⟩

theorem Accessible.cluster (h : Accessible b S x) (hb : b.ForwardComplete)
    (hy : MapClusterPt y atTop (b.run x)) : Accessible b S y := by
  intro T ht
  by_contra hn
  have he := hy.frequently (isClosed_closure.isOpen_compl.mem_nhds hn)
  obtain ⟨t,h₁,h₂⟩ := frequently_atTop.mp he 0
  exact h₂ (h.shift hb h₁ T ht)

theorem Accessible.mono (h : Accessible b S x) {V : Set ℂ} (hV : S ⊆ V) :
    Accessible b V x := fun T ht =>
  closure_mono (s := Tracks b S T) (fun _ hy t hh => hV (hy t hh)) (h T ht)

theorem Reaches.trapped (h : Reaches b S r) (hr : 0 < r) (hb : b.ForwardComplete)
    (hv : f.Reverses b) : ∃ x, x ≠ 0 ∧ b.Trapped x r ∧ Accessible b S x := by
  let K := S ∩ closedBall 0 r
  let P (T : ℝ) := sphere (0:ℂ) r ∩ closure (Tracks b K T)
  have hP (T : ℝ) : IsClosed (P T) := isClosed_sphere.inter isClosed_closure
  have ha : Antitone P := by
    intro t u htu
    exact inter_subset_inter_right _ (closure_mono
      (fun x hx s hs => hx s (Icc_subset_Icc_right htu hs)))
  have hn (T : ℝ) : (P T).Nonempty := by
    obtain ⟨δ,hδ,hd⟩ := f.small_for_finite_time T hr
    obtain ⟨x,hx,u,hu,hy,hz⟩ := h δ hδ
    have ht : T ≤ u := by
      by_contra! ht
      have hh := (hd _ hz u ⟨hu,ht.le⟩).2
      rw [(hv.backward _ _ hu (hb _ _ hu)).2,hx] at hh
      exact lt_irrefl _ hh
    exact ⟨x,mem_sphere_zero_iff_norm.mpr hx,
      subset_closure (fun s hs => hy s (Icc_subset_Icc_right ht hs))⟩
  have hc (T : ℝ) := (isCompact_sphere (0:ℂ) r).of_isClosed_subset (hP T) inter_subset_left
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    P ha.directed_ge hn hc hP
  have h₀ := mem_sphere_zero_iff_norm.mp (mem_iInter.mp hx 0).1
  have hs : Accessible b K x := fun T _ => (mem_iInter.mp hx T).2
  refine ⟨x,norm_pos_iff.mp (h₀.symm ▸ hr),fun t ht => ⟨hb _ _ ht,?_⟩,
    hs.mono inter_subset_left⟩
  exact mem_closedBall_zero_iff.mp (closure_minimal (s := K) inter_subset_right
    isClosed_closedBall (hs.stays hb ht))

end Plane.Sector
