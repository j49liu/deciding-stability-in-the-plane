import Plane.FocalDecision

/-! # A finite cutoff depending only on polynomial degree

No effectiveness is claimed for the function taking the degree to the cutoff.
We parametrize simultaneously by all jets of the prescribed degree and
adjoin the finitely many coordinates to the rational algebra.
-/
noncomputable section
namespace Plane.Focal
open Return.Rotation Return.Rotation.Complexification

/-- The center condition is determined by a finite return displacement jet
uniformly over a family with a Noetherian coefficient algebra. -/
theorem finite_cutoff {α : Type} {A : Subalgebra ℚ (α → ℝ)} [IsNoetherianRing A]
    {F : ℕ → Vector α} (hJ : F 0 = J) (hf : ∀ i, Field A (i+1) (F i)) :
    ∃ N : ℕ, ∀ (a : α) (f : ℂ → ℂ), Taylor F a f → ∀ (h : Return.Rotation.Field f)
      (m : MapData h) (p : Series), HasFPowerSeriesAt (fun r => m.P r - r) p 0 →
        (Center (flow h) ↔ Prefix p N) := by
  obtain ⟨V,c,q⟩ := all_orders hJ hf
  obtain ⟨N,hN⟩ := q.cutoff
  refine ⟨N+1,fun a f ht h m p hp => ?_⟩
  rw [hN a f ht h,← (q.tests ht m hp).prefix (N+1)]
  constructor
  · rintro hh (_|i) hi
    · rfl
    · exact hh i (by omega)
  · exact fun hh i hi => hh (i+1) (by omega)

abbrev Expansion := FormalMultilinearSeries ℝ ℂ ℂ

def FiniteDegree (d : ℕ) (p : Expansion) :=
  ∀ i ≥ d, ∀ z : ℂ, p (i+1) (fun _ => z) = 0

private abbrev Bundle (d : ℕ) :=
  {p : Expansion // (∀ z, p 1 (fun _ => z) = Complex.I * z) ∧ FiniteDegree d p}

private theorem finite_algebra (d : ℕ) :
    ∃ A : Subalgebra ℚ (Bundle d → ℝ), A.FG ∧
      ∀ i, Field A (i+1) (diagonal Subtype.val i) := by
  let B := (i : Fin d) × (Fin (i.val+1) → Bool) × Bool
  let v (b : B) (a : Bundle d) := part b.2.2
    (a.val (b.1.val+1) (fun j => dir (b.2.1 j)))
  let A := Algebra.adjoin ℚ (Set.range v)
  refine ⟨A,Subalgebra.fg_def.mpr ⟨_,Set.finite_range v,rfl⟩,?_⟩
  let s (a : Bundle d) : Expansion := fun n => if n ≤ d then a.val n else 0
  have hs : diagonal s = diagonal (α := Bundle d) Subtype.val := by
    funext i a z
    by_cases hi : i < d
    · simp only [diagonal,s,ite_eq_left (show i+1 ≤ d by omega)]
    · simp only [diagonal,s,ite_eq_right (show ¬i+1 ≤ d by omega),
        a.property.2 i (by omega),_root_.zero_apply]
  rw [← hs]
  apply diagonal_field
  intro n e b
  by_cases hn : n < d
  · simp only [s,ite_eq_left (show n+1 ≤ d by omega)]
    exact Algebra.subset_adjoin (show _ ∈ Set.range v from ⟨⟨⟨n,hn⟩,e,b⟩,rfl⟩)
  · have he : (fun a => part b (s a (n+1) fun j => dir (e j))) = 0 := by
      funext a
      simp [s,part,show ¬n+1 ≤ d by omega]
    rw [he]
    exact A.zero_mem

theorem polynomial_cutoff (d : ℕ) :
    ∃ N : ℕ, ∀ (f : ℂ → ℂ) (q : Expansion), HasFPowerSeriesAt f q 0 →
      FiniteDegree d q → ∀ (h : Return.Rotation.Field f) (m : MapData h) (p : Series),
        HasFPowerSeriesAt (fun r => m.P r - r) p 0 → (Center (flow h) ↔ Prefix p N) := by
  obtain ⟨A,hA,hf⟩ := finite_algebra d
  have : Algebra.FiniteType ℚ A := A.fg_iff_finiteType.mp hA
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℚ A
  have hj : diagonal (α := Bundle d) Subtype.val 0 = J := by
    funext a z
    exact a.property.1 z
  obtain ⟨N,hN⟩ := finite_cutoff hj hf
  refine ⟨N,fun f q hq hd h m p hp => ?_⟩
  have hv (z : ℂ) : q 1 (fun _ => z) = Complex.I * z :=
    DFunLike.congr_fun (hq.hasFDerivAt.unique h.linear) z
  exact hN ⟨q,hv,hd⟩ f (Taylor.of_series hq h.zero (fun _ _ => rfl)) h m p hp

end Plane.Focal
