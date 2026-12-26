import Plane.AlgebraicSeriesGuess

/-! # Nonaccumulation depends only on the vector field germ

The polynomial degree and the size of the disk of agreement need not be
computable from the name, or even bounded across the family.
-/
namespace Plane.Return
open LocalFlow Set Filter Topology Predictor Evolution.PolynomialChart

variable {F X : ℂ → ℂ} {f b : Evolution ℂ} {U C : Set ℂ} {x : ℂ}

theorem transfer_orbit (hf : ODE.Realizes f F) (hb : ODE.Realizes b X)
    (he : EqOn F X U) (hp : f.Returns x) (hs : orbit f x ⊆ U) :
    b.Returns x ∧ orbit f x = orbit b x := by
  have h := hf.solve x hp.live
  have hx : ODE.Solves X x (f.run x) := by
    refine ⟨h.1,fun t ht => ?_⟩
    change HasDerivWithinAt _ (X _) _ _
    rw [← he (hs ⟨t,ht,hp.live t ht,rfl⟩)]
    exact h.2 t ht
  have ht := hb.maximal x _ hx
  constructor
  · obtain ⟨t,ht',_,h₀⟩ := hp
    exact ⟨t,ht',(ht t ht'.le).1,(ht t ht'.le).2.trans h₀⟩
  ext y
  exact ⟨fun ⟨t,hu,_,hy⟩ => ⟨t,hu,(ht t hu).1,(ht t hu).2.trans hy⟩,
    fun ⟨t,hu,_,hy⟩ => ⟨t,hu,hp.live t hu,(ht t hu).2.symm.trans hy⟩⟩

theorem transfer_periodic (hf : ODE.Realizes f F) (hb : ODE.Realizes b X)
    (he : EqOn F X U) (hp : Periodic f C) (hs : C ⊆ U) : Periodic b C := by
  obtain ⟨x,hx,hr,rfl⟩ := hp
  exact ⟨x,hx,transfer_orbit hf hb he hr hs⟩

theorem transfer_cycle (hf : ODE.Realizes f F) (hb : ODE.Realizes b X)
    (hu : IsOpen U) (he : EqOn F X U) (hc : C ∈ LimitCycles f) (hs : C ⊆ U) :
    C ∈ LimitCycles b := by
  obtain ⟨hp,V,hV,hs',hi⟩ := hc
  refine ⟨transfer_periodic hf hb he hp hs,V ∩ U,hV.inter hu,subset_inter hs' hs,
    fun D hd hd' => hi D ?_ (hd'.trans inter_subset_left)⟩
  exact transfer_periodic hb hf he.symm hd (hd'.trans inter_subset_right)

theorem noSmall_of_finite {r : ℝ} (hr : 0 < r)
    (hf : {C ∈ LimitCycles f | C ⊆ Metric.ball 0 r}.Finite) : NoSmallIsolated f := by
  have ha : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ C ∈ {C ∈ LimitCycles f | C ⊆ Metric.ball 0 r},
      ¬ C ⊆ Metric.ball 0 ε := by
    apply (eventually_all_finite hf).mpr
    rintro C ⟨⟨⟨x,hx,_,rfl⟩,_⟩,_⟩
    filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hx)] with ε hε
    intro h
    have hh := h (orbit_self f x)
    rw [Metric.mem_ball,dist_zero_right] at hh
    exact hh.not_ge hε.2.le
  obtain ⟨ε,hε,hh⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hr)).and ha).exists
  exact ⟨ε,hε.1,fun C hc hs => hh C ⟨hc,hs.trans (Metric.ball_subset_ball hε.2.le)⟩ hs⟩

theorem polynomial_germ (h : Hilbert16.ODE.Uniform) (d : ℕ) (A : ℕ → ℕ → ℂ)
    (hf : ODE.Realizes f F) (hi : Cycle.Isolated F)
    (he : F =ᶠ[𝓝 0] raw d A) : NoSmallIsolated f := by
  obtain ⟨R,hR,hu⟩ := hi
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp he
  have ho : ODE.Realizes (original d A) (raw d A) :=
    realizes_lip (raw_regular _ _).locallyLipschitz (raw_zero _ _)
  let U := Metric.ball (0:ℂ) (min R r)
  have hx : EqOn F (raw d A) U := fun _ hz => he (lt_min_iff.mp (Metric.mem_ball.mp hz)).2
  apply noSmall_of_finite (lt_min hR hr)
  obtain ⟨B,hB⟩ := raw_cycle_bound h d
  have hfin : (realCycles d A).Finite := finite_of_encard_le_coe (hB A)
  apply Set.Finite.of_finite_image (f := Set.image Complex.equivRealProdCLM)
    _ (image_injective.mpr Complex.equivRealProdCLM.injective).injOn
  apply hfin.subset
  rintro _ ⟨C,⟨hc,hs⟩,rfl⟩
  have hv := transfer_cycle hf ho Metric.isOpen_ball hx hc hs
  obtain ⟨x,hz,hp,rfl⟩ := hv.1
  have hm := hs (orbit_self _ x)
  have hn : ‖x‖ < R := by
    rw [Metric.mem_ball,dist_zero_right] at hm
    exact (lt_min_iff.mp hm).1
  exact gerko_limit hp (by rw [← hx hm]; exact hu x hz hn) hv

end Plane.Return

namespace Plane.AlgebraicSeries.Guess
open Euler.Net Filter Topology Return.Predictor Evolution.PolynomialChart

def PolynomialAtZero (V : ℂ → ℂ) :=
  ∃ (d : ℕ) (A : ℕ → ℕ → ℂ), V =ᶠ[𝓝 0] raw d A

/-- A single predictor for all degrees, with no degree or tails in the input. -/
theorem polynomial_predictions (u : Hilbert16.ODE.Uniform)
    {g : Isolates.Graph} {D : ℕ → Prop} {F : ℕ → ℂ → ℂ} (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (F e)))
    (hm : ∀ e, D e → Monodromic (F e))
    (hp : ∀ e, D e → PolynomialAtZero (F e)) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
      ∀ᶠ n in atTop, Correct (ODE.LS (F e)) (ODE.LAS (F e)) (G e n) := by
  refine predictions_for hg h hm ?_
  intro e he V hl hz _ hv heq
  obtain ⟨d,A,ha⟩ := hp e he
  exact Return.polynomial_germ u d A (LocalFlow.realizes_lip hl hz) hv.1 (heq.trans ha)

end Plane.AlgebraicSeries.Guess
