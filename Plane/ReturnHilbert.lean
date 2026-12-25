import Plane.ReturnTube
import Plane.ReturnPredict

/-!
# A finite revision bound from the number of isolated periodic orbits

All geometric data concern one transverse ray. Finiteness alone is supplied
to the theorem. The algorithm requires no input bound on cycle counts.
-/
namespace Plane.Return.Predictor
open Filter Set Topology Scalar

variable {E : Type*} [NormedAddCommGroup E] {f : Evolution E}
    {P : ℝ → ℝ} {a : ℝ}

/-- The sample sequence of Section 8, indexed from zero. -/
noncomputable def sample (a : ℝ) (j : ℕ) := a / (j+2 : ℝ)

theorem sample_interval (ha : 0 < a) (j : ℕ) : sample a j ∈ Ioo 0 a :=
  ⟨by unfold sample; positivity,div_lt_self ha (by linarith [(Nat.cast_nonneg (α := ℝ) j)])⟩

theorem sample_smaller (ha : 0 < a) : StrictAnti (sample a) := by
  intro i j hij
  exact div_lt_div_of_pos_left ha (by positivity)
    (add_lt_add_left (by exact_mod_cast hij) _)

theorem sample_zero (a : ℝ) : Tendsto (sample a) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

structure AnalyticSection (f : Evolution E) (P : ℝ → ℝ) (a : ℝ)
    extends Section f P a where
  analytic : AnalyticOnNhd ℝ P (Ioo 0 a)
  no_earlier : toSection.First
  projection : toSection.Projection
  through_zero : ray 0 = 0
  ray_cont : ContinuousOn ray (Ici 0)

theorem AnalyticSection.count (s : AnalyticSection f P a) (hf : (LimitCycles f).Finite) :
    (∀ r ∈ Ioo 0 a, P r = r) ∨
      ((Fixed P a).Finite ∧ (Fixed P a).ncard ≤ (LimitCycles f).ncard) :=
  s.toSection.fixed_count s.analytic s.no_earlier
    (s.toSection.tubes_of_projection s.no_earlier s.projection s.ray_cont s.through_zero) hf

/-- Each switch after the initial answer gives a distinct limit cycle.
The section intersections are strictly ordered. -/
theorem switch_cycles {I O : Test} {e : ℕ} {x : ℕ → ℝ} (s : AnalyticSection f P a)
    (hf : (LimitCycles f).Finite) (T : Tests I O e P x a) :
    ∃ r : ℕ → ℝ, StrictAntiOn r (Switches I O e) ∧ MapsTo r (Switches I O e) (Crossing P a) ∧
      MapsTo (fun j => orbit f (s.ray (r j))) (Switches I O e) (LimitCycles f) ∧
      InjOn (fun j => orbit f (s.ray (r j))) (Switches I O e) := by
  by_cases hc : ∀ r ∈ Ioo 0 a, P r = r
  · have he : Switches I O e = ∅ := by ext; simp [Switches,Changes,T.center hc]
    rw [he]
    exact ⟨fun _ => 0,by simp [StrictAntiOn],by simp [MapsTo],by simp [MapsTo],by simp⟩
  obtain ⟨hfin,_⟩ := (s.count hf).resolve_left hc
  obtain ⟨r,hr,hr'⟩ := T.nested hfin
  refine ⟨r,hr',hr,?_,?_⟩
  · intro j hj
    apply s.toSection.limit_cycle s.no_earlier
      (s.toSection.tubes_of_projection s.no_earlier s.projection s.ray_cont s.through_zero)
      (hr hj).1
    have h0 : r j ∈ (Fixed P a \ {r j})ᶜ := by simp
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hfin.sdiff.isClosed.isOpen_compl.mem_nhds h0), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds (hr hj).1.1)] with y hy hy' hy'' he
    exact hy ⟨⟨hy'',he⟩,hy'⟩
  · intro i hi j hj he
    exact hr'.injOn hi hj
      (s.toSection.cycle_injective s.no_earlier (hr hi).1 (hr hj).1 he)

/-- For every promised input, the pair of guesses stabilizes to the
two flow stability answers with at most one revision beyond the number
of limit cycles. A uniform Hilbert bound can therefore be substituted. -/
theorem bounded_predictions
    (f : ℕ → Evolution E) (D : ℕ → Prop) (P : ℕ → ℝ → ℝ) (a : ℕ → ℝ)
    (s : ∀ e, D e → AnalyticSection (f e) (P e) (a e))
    (hf : ∀ e, D e → (LimitCycles (f e)).Finite)
    {L R : ℕ → ℕ → Prop} (hl : Enumerable L) (hr : Enumerable R)
    (hin : ∀ e, D e → ∀ j, L e j ↔ P e (sample (a e) j) < sample (a e) j)
    (hout : ∀ e, D e → ∀ j, R e j ↔ sample (a e) j < P e (sample (a e) j)) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
      (∀ᶠ n in atTop, Correct (f e).LS (f e).LAS (G e n)) ∧
      (Changes (G e)).Finite ∧ (Changes (G e)).ncard ≤ 1 + (LimitCycles (f e)).ncard := by
  have hd (e : ℕ) (he : D e) := (s e he).count (hf e he)
  obtain ⟨G,hG,h⟩ := flow_predictions f D P a (fun e => sample (a e))
    (fun e he => (s e he).toSection) (fun e he => sample_interval (s e he).germ.radius)
    (fun e he => sample_smaller (s e he).germ.radius) (fun e _ => sample_zero _)
    (fun e he => (hd e he).imp_right (fun h => (s e he).germ.no_small_fixed h.1))
    hl hr hin hout
  refine ⟨G,hG,fun e he => ?_⟩
  obtain ⟨ht,hr'⟩ := h e he
  obtain ⟨hc,hn⟩ := hr' ((hd e he).imp_right And.left)
  refine ⟨ht,hc,hn.trans (Nat.add_le_add_left ?_ _)⟩
  rcases hd e he with h'|⟨hfin,hle⟩
  · have hnone : Crossing (P e) (a e) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro r hcr
      obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hcr.2.1 _ isOpen_Ioo hcr.1.1
      exact (show P e y < y from hy').ne (h' y hy)
    simp [hnone]
  · exact (ncard_le_ncard (fun _ h => h.1) hfin).trans hle

end Plane.Return.Predictor
