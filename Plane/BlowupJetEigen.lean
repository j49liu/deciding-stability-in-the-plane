import Plane.BlowupJetLinear

/-!
# Effective spectral tests for the Jacobian of an analytic germ

The eigenvalues are ordered. The extra case of a negative discriminant
lets us answer the tests without an invariant-axis promise.
-/
noncomputable section
namespace Plane.BlowupJet.Eigen
open AlgebraicSeries Euler Euler.Net Focal.Exact
open Isolates (Graph Coeff)

def Has (P : ℝ → ℝ → Prop) (t d : ℝ) := ∃ l m, RealPair t d l m ∧ P l m

variable {t d l m l' m' : ℝ} {P : ℝ → ℝ → Prop}

theorem RealPair.disc (h : RealPair t d l m) : t^2 - 4*d = (m-l)^2 := by
  rw [← h.2.1,← h.2.2]
  ring

theorem RealPair.unique (h : RealPair t d l m) (h' : RealPair t d l' m') :
    l = l' ∧ m = m' := by
  have he := sq_eq_sq_iff_eq_or_eq_neg.mp (h.disc.symm.trans h'.disc)
  have hl := h.1
  have hl' := h'.1
  have ht := h.2.1.trans h'.2.1.symm
  rcases he with he|he <;> constructor <;> linarith

theorem RealPair.algebraic (h : RealPair t d l m)
    (ht : IsAlgebraic ℚ t) (hd : IsAlgebraic ℚ d) :
    IsAlgebraic ℚ l ∧ IsAlgebraic ℚ m := by
  have h4 : IsAlgebraic ℚ (4:ℝ) := by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℝ) 4)
  have h2 : IsAlgebraic ℚ (2:ℝ) := by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
  have hu : IsAlgebraic ℚ (m-l) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [← h.disc]
    exact (ht.pow _).sub (h4.mul hd)
  constructor
  · rw [show l = (t-(m-l))*2⁻¹ by rw [← h.2.1];ring]
    exact (ht.sub hu).mul h2.inv
  · rw [show m = (t+(m-l))*2⁻¹ by rw [← h.2.1];ring]
    exact (ht.add hu).mul h2.inv

theorem pair_of_nonneg (h : 0 ≤ t^2 - 4*d) : ∃ l m, RealPair t d l m := by
  refine ⟨(t-Real.sqrt (t^2-4*d))/2,(t+Real.sqrt (t^2-4*d))/2,
    by linarith [Real.sqrt_nonneg (t^2-4*d)],by ring,?_⟩
  linarith [Real.sq_sqrt h]

theorem not_has_iff : ¬ Has P t d ↔ t^2 - 4*d < 0 ∨ Has (fun l m => ¬ P l m) t d := by
  constructor
  · intro hn
    rcases lt_or_ge (t^2 - 4*d) 0 with hd|hd
    · exact .inl hd
    obtain ⟨l,m,h⟩ := pair_of_nonneg hd
    exact .inr ⟨l,m,h,fun hp => hn ⟨l,m,h,hp⟩⟩
  · rintro (hd|⟨l,m,h,hn⟩) ⟨l',m',h',hp⟩
    · rw [h'.disc] at hd
      exact (sq_nonneg _).not_gt hd
    · obtain ⟨rfl,rfl⟩ := h.unique h'
      exact hn hp

theorem has_iff (ht : IsAlgebraic ℚ t) (hd : IsAlgebraic ℚ d) :
    Has P t d ↔ ∃ n k : ℕ, RealPair t d (algebraicNames.val n) (algebraicNames.val k) ∧
      P (algebraicNames.val n) (algebraicNames.val k) := by
  constructor
  · rintro ⟨l,m,h,hp⟩
    obtain ⟨hl,hm⟩ := h.algebraic ht hd
    obtain ⟨n,rfl⟩ := (algebraic_range _).mpr hl
    obtain ⟨k,rfl⟩ := (algebraic_range _).mpr hm
    exact ⟨_,_,h,hp⟩
  · rintro ⟨n,k,h,hp⟩
    exact ⟨_,_,h,hp⟩

theorem has_test (hp : Test P) : Test (Has P) := by
  have hy {Q} (hq : Test Q) {α : Type} [Primcodable α] {f g : α → ℝ} (hf : Value f)
      (hg : Value g) : REPred (fun i => Has Q (f i) (g i)) := by
    have he (i : α) := has_iff (P := Q) (algebraic hf i) (algebraic hg i)
    simp only [he,RealPair]
    apply enum_exists
    apply enum_exists
    have hl := Known.code algebraicNames (Primrec.snd.comp (Primrec.fst (α := α × ℕ) (β := ℕ)))
    have hm := Known.code algebraicNames (Primrec.snd (α := α × ℕ) (β := ℕ))
    exact both (both (le_re hl hm) (both ((hl.add hm).eq_re (hf.comp (Primrec.fst.comp .fst)))
      ((hl.mul hm).eq_re (hg.comp (Primrec.fst.comp .fst))))) (hq _ hl hm).1
  intro α _ f g hf hg
  refine ⟨hy hp hf hg,?_⟩
  simp only [not_has_iff]
  have h4 : Value (fun _ : α => 4) := by simpa using Known.nat algebraicNames (Primrec.const (α := α) 4)
  exact either (((hf.pow (.const 2)).sub (h4.mul hg)).lt_re (Known.zero _)) (hy hp.not hf hg)

end Plane.BlowupJet.Eigen
