import Plane.SlitCenter

/-! # The monodromic procedure with a known first-return interval -/
noncomputable section
namespace Plane.Slit
open Set Filter Topology Scalar Numeric Euler Euler.Net Probe Return Return.Predictor

variable {D : ℕ → Prop} {f b : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}
  {v : ℕ → ℂ} {a : ℕ → ℝ} {P : ℕ → ℝ → ℝ}

theorem Input.displacement (h : Input D f F v a P) (o : Bool) :
    ∃ A : ℕ × QCode → Prop, REPred A ∧ ∀ i, D i → ∀ q, Inside q →
      (A (i,q) ↔ compareAt o (a i * val q) (P i (a i * val q))) := by
  have hp := Primrec.fst (α := ℕ) (β := QCode)
  have hk := (h.radius.precomp hp).mul (Known.const .snd)
  have hs := (h.field.weaken (D' := UnitDomain D) (fun _ _ hh => hh.1)).precomp hp
  obtain ⟨A,hA,he⟩ := search (d := fun p : ℕ × QCode => D p.1) hs
    (h.direction.precomp hp) hk o
  refine ⟨A,hA,fun i hi q hq => ?_⟩
  have sr := h.rays i hi
  have ht : a i * val q ∈ Ioo 0 (a i) :=
    ⟨mul_pos sr.germ.radius hq.1,mul_lt_of_lt_one_right sr.germ.radius hq.2⟩
  exact he (i,q) hi _ _ (sr.hits _ ht) (h.field.continuous i hi) (h.field.solves i hi)

/-- The field need only be analytic along the certified return arcs. -/
def RegularArcs (h : Input D f F v a P) :=
  ∀ i (hi : D i), ∀ r ∈ Ioo 0 (a i), ∀ t ∈ Icc 0 ((h.rays i hi).time r),
    AnalyticAt ℝ (F i) ((f i).run (pt (v i) r) t)

theorem Input.analytic_returns (h : Input D f F v a P) (ha : RegularArcs h)
    (hr : ∀ i, D i → (f i).Reverses (b i)) :
    ∀ i, D i → AnalyticOnNhd ℝ (P i) (Ioo 0 (a i)) :=
  fun i hi r hx => (analytic_at (T := (h.rays i hi).time)
    (hr i hi) (h.field.solves i hi)
    ((isOpen_Ioo.eventually_mem hx).mono fun u hu => (h.rays i hi).hits u hu)
    (ha i hi r hx)).2

theorem Input.center (h : Input D f F v a P) (ha : RegularArcs h)
    (hr : ∀ i, D i → (f i).Reverses (b i)) :
    ∃ A, REPred A ∧ ∀ i, D i → (A i ↔ ¬ ((f i).LS ∧ Rotation.Center (f i))) := by
  obtain ⟨L,hL,h₁⟩ := h.displacement false
  obtain ⟨R,hR,h₂⟩ := h.displacement true
  let M (i : ℕ) (q : QCode) := Inside q ∧ (L (i,q) ∨ R (i,q))
  have hm : REPred fun i => ∃ q, M i q :=
    enum_exists (P := M) (both (inside_pr.comp .snd).computablePred.to_re (either hL hR))
  refine ⟨_,hm,fun i hi => ?_⟩
  rw [← (h.rays i hi).identity_iff (hr i hi) (h.analytic_returns ha hr i hi),← dense_test (h.rays i hi)]
  apply exists_congr
  intro q
  refine and_congr_right fun hq => ?_
  rw [h₁ i hi q hq,h₂ i hi q hq]
  exact ⟨fun h => h.elim (fun hh => LT.lt.ne hh) (fun hh => LT.lt.ne' hh), Ne.lt_or_gt⟩

theorem Input.analytic_predictions (h : Input D f F v a P) (ha : RegularArcs h)
    (hr : ∀ i, D i → (f i).Reverses (b i)) (hn : ∀ i, D i → NoSmallIsolated (f i)) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
      ∀ᶠ n in atTop, Correct (f e).LS (f e).LAS (G e n) :=
  h.local_predictions (h.analytic_returns ha hr) hn

open Evolution.PolynomialChart LocalFlow in
theorem Input.polynomial_predictions {d B : ℕ} {C : ℕ → ℕ → ℕ → ℂ}
    (h : Input D (fun e => original d (C e)) (fun e => raw d (C e)) v a P)
    (hp : DegreePrediction d B) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
      (∀ᶠ n in atTop, Correct (original d (C e)).LS (original d (C e)).LAS (G e n)) ∧
      (Changes (G e)).Finite ∧ (Changes (G e)).ncard ≤ 1 + B := by
  apply h.polynomial hp
  refine h.analytic_returns (b := fun e => negative d (C e)) ?_
    (fun e _ => reverses (raw_regular _ _) (raw_zero _ _))
  intro i _ r _ t _
  exact Finset.analyticAt_fun_sum (f := forms (C i)) (Finset.Icc 1 d)
    (fun j _ => forms_analytic (C i) j _)

end Plane.Slit
