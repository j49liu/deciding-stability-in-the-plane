import Plane.SectorAnalytic
import Plane.SectorClassify

/-!
# The analytic sector lemma

The forward parameter below runs toward zero for the reverse divided
field. Multiplying the residual field by the squared radius treats
finite and infinite endpoints uniformly. Existence of a trajectory in
the closed sector already suffices. It can then be chosen in the open
sector or along a locally invariant arm, with a limiting direction.
-/
namespace Plane.Sector
open Filter Topology Set LocalFlow

variable {X : ℂ → ℂ} {R r : ℝ} {ι : Type} [Fintype ι] [Nonempty ι]
    (D : Reduction X R) (P : Fan ι r)

def HalfDeparture :=
  ∃ (i : P.Cut) (b d : Evolution ℂ), D.Oriented (P.region i) b ∧ b.Reverses d ∧
    HalfOrbit b d (P.region i) r

def ClosedDeparture :=
  ∃ (i : P.Cut) (b : Evolution ℂ), D.Oriented (P.region i) b ∧
    ∃ x, x ≠ 0 ∧ b.Attracted x ∧ ∀ t, 0 ≤ t → b.run x t ∈ closure (P.region i)

theorem Reduction.half (h : HalfDeparture D P) : Departure D P := by
  obtain ⟨i,b,d,ho,hr,ht⟩ := h
  have hw : b.ForwardComplete := by
    rcases ho with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact D.pos.complete
    exact D.neg.complete
  exact ⟨i,b,ho,ht.tail hr hw (P.region_open i)⟩

theorem Reduction.closed (h : Departure D P) : ClosedDeparture D P := by
  obtain ⟨i,b,ho,x,hx,ha,ht,_⟩ := h
  have hw : b.ForwardComplete := by
    rcases ho with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact D.pos.complete
    exact D.neg.complete
  exact ⟨i,b,ho,x,hx,ht,fun _ h => ha.stays hw h⟩

theorem Model.half {Y : ℂ → ℂ} (N : Model Y) (hy : AnalyticAt ℝ Y 0)
    (hp : P.Equilibria X) (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0)
    (hn : ¬ X =ᶠ[𝓝 0] 0) (hr : 0 < r) (i : P.Cut)
    {x : ℂ} (hx : x ≠ 0) (ht : N.flow.Attracted x)
    (hc : ∀ t, 0 ≤ t → N.flow.run x t ∈ closure (P.region i)) :
    HalfOrbit N.flow N.back (P.region i) r := by
  have hB : AnalyticAt ℝ N.F 0 := hy.congr N.eq.symm
  obtain ⟨a,ha',h⟩ := P.classified hp ha hz hn hr N.solves
    (evolution_solves_lip N.lip.neg (by simp [N.zero])) hB
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0:ℝ)).and (ht.small (lt_min hr ha')))
  have ht₀ := (hT T le_rfl).1
  let y := N.flow.run x T
  have he (u : ℝ) (hu : 0 ≤ u) : N.flow.run y u = N.flow.run x (T+u) :=
    (N.flow.evolve x T u ht₀ hu (N.complete _ _ (add_nonneg ht₀ hu))).symm
  have hh (u : ℝ) (hu : 0 ≤ u) : ‖N.flow.run y u‖ < min r a :=
    (congrArg norm (he u hu)).trans_lt (hT _ (le_add_of_nonneg_right hu)).2
  have hc' (u : ℝ) (hu : 0 ≤ u) : N.flow.run y u ∈ closure (P.region i) := by
    rw [he u hu]
    exact hc _ (add_nonneg ht₀ hu)
  have hy₀ : y ≠ 0 := N.reverses.nonzero hx ht₀ (N.complete _ _ ht₀)
  have hty := Ray.attracted_after ht ht₀
  obtain ⟨v,hv,hu,hev⟩ := P.excluded i
  have hd : N.flow.HasDirection y :=
    direction N.reverses N.solves hB hy₀ hty hv hu (fun t ht =>
      hev _ (hc' _ ht.le) (N.reverses.nonzero hy₀ ht.le (N.complete _ _ ht.le))
        (lt_min_iff.mp (hh _ ht.le)).1)
  have hsmall : Classified N.flow N.back N.F (P.region i) (min r a) :=
    fun z h₁ h₂ h₃ => h i z h₁ h₂ (lt_min_iff.mp h₃).2
  obtain ⟨w,hw,htw,hdw,hs,hv⟩ := hsmall.halfOrbit_of_stays (lt_min hr ha')
    N.reverses N.complete N.solves (P.region_open i) hy₀ hty hd hc'
  exact ⟨w,hw,htw,hdw,fun u hu => (lt_min_iff.mp (hs u hu)).1,hv⟩

theorem Reduction.half_of_closed (hp : P.Equilibria X) (ha : AnalyticAt ℝ X 0)
    (hz : X 0 = 0) (hn : ¬ X =ᶠ[𝓝 0] 0) (hr : 0 < r) (h : ClosedDeparture D P) :
    HalfDeparture D P := by
  obtain ⟨i,b,ho,x,hx,ht,hc⟩ := h
  rcases ho with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact ⟨i,_,_,.inl ⟨h,rfl⟩,D.pos.reverses,
      D.pos.half P D.analytic hp ha hz hn hr i hx ht hc⟩
  exact ⟨i,_,_,.inr ⟨h,rfl⟩,D.neg.reverses,
    D.neg.half P D.analytic.neg hp ha hz hn hr i hx ht hc⟩

theorem Reduction.criterion (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hn : ¬ X =ᶠ[𝓝 0] 0)
    (hr : 0 < r) (hle : r ≤ R) (hp : P.Equilibria X) :
    (¬ ODE.LS X ↔ HalfDeparture D P) ∧ (¬ ODE.LS X ↔ ClosedDeparture D P) := by
  have h := D.test P hr hle hp
  have h₁ := D.half_of_closed P hp ha hz hn hr
  exact ⟨⟨h₁ ∘ D.closed P ∘ h.mp,h.mpr ∘ D.half P⟩,
    ⟨D.closed P ∘ h.mp,h.mpr ∘ D.half P ∘ h₁⟩⟩

/-- The sector lemma. The only hypotheses are on the original field. -/
theorem sector_lemma (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0)
    (hn : ¬ X =ᶠ[𝓝 0] 0) (hi : ¬ Cycle.Isolated X) :
    ∃ (R r : ℝ) (D : Reduction X R) (m : ℕ) (P : Fan (Fin (m+1)) r),
      0 < r ∧ r ≤ R ∧ P.Equilibria X ∧
      (¬ ODE.LS X ↔ HalfDeparture D P) ∧ (¬ ODE.LS X ↔ ClosedDeparture D P) := by
  obtain ⟨R,r,D,m,P,hr,hle,hp,_⟩ := analytic_test ha hz hn hi
  exact ⟨R,r,D,m,P,hr,hle,hp,D.criterion P ha hz hn hr hle hp⟩

end Plane.Sector
