import Plane.ScoreLattice
import Scalar.CurveApprox
import Scalar.Computation
import OAI.NumberTheory.SingleFold.Main

/-!
# Lemma on horizontal bands

The proof needs only an ordinary Diophantine representation. The last
theorem gets one by forgetting uniqueness in the single-fold theorem.
-/
noncomputable section
namespace Plane
open Scalar Scalar.Penalty Real

structure BandScore (U : ℕ → ℕ → Prop) (H : ℕ → ℝ → ℝ → ℝ) : Prop where
  syntax_ : Sine (fun e (z : Fin 2 → ℝ) => H e (z 0) (z 1))
  nonneg : ∀ e x y, 0 ≤ H e x y
  origin : ∀ e, H e 0 0 = 9
  evenX : ∀ e x y, H e (-x) y = H e x y
  evenY : ∀ e x y, H e x (-y) = H e x y
  missing : ∀ e n, ¬ U e n → ∀ x y, |abs y - π * n| ≤ 1/64 → 1 < H e x y
  accepted : ∀ e n, U e n →
    ∃ η : ℝ, 0 < η ∧ ∀ M : ℝ, ∃ R : ℝ, M < R ∧ 0 < R ∧
      ∀ y, |abs y - π * n| < η → H e R y < 1/4 ∧ H e (-R) y < 1/4

namespace Score
variable {m : ℕ} {F : ℕ → (Coordinates m → ℝ) → ℝ}

def curve (l : Coordinates m → ℕ) (x : ℝ) (i : Coordinates m) : ℝ :=
  harmonic (l i) x

theorem curve_even (l : Coordinates m → ℕ) (x : ℝ) : curve l (-x) = curve l x :=
  funext fun i => harmonic_even (l i) x

theorem curve_zero (l : Coordinates m → ℕ) : curve l 0 = 0 := by
  funext i
  simp [curve,Scalar.harmonic]

theorem surface_sine (hF : PolynomialSubst F) (l : Coordinates m → ℕ) (K d : ℕ) :
    Sine (fun e (z : Fin 2 → ℝ) => surface K d F e (curve l (z 0)) (z 1)) := by
  let g (i : Coordinates m) (z : Fin 2 → ℝ) := lift (curve l (z 0)) i
  have hh (i : Coordinates m) : Sine (fun _ (z : Fin 2 → ℝ) => curve l (z 0) i) :=
    (Sine.coord 0).mul (((Sine.coord 0).pow (2*l i+1)).sin (by simp))
  have hg (i) : Sine (fun _ => g i) := by
    cases i with
    | none => exact hh none
    | some i => exact (hh (some i)).pow 2
  have hz (i) : g i 0 = 0 := by
    cases i <;> simp [g,curve_zero,lift]
  have hs : Sine (fun _ z => ∑ i, g i z ^ 2) :=
    Sine.sum (F := fun i _ z => g i z ^ 2) Finset.univ (fun i _ => (hg i).pow 2)
  have hw : Sine (fun e z => weight K d e (fun i => g i z)) := by
    change Sine (fun e z => (K : ℝ) * (5 + e + 2 * ∑ i, g i z ^ 2) ^ d)
    simpa using (Sine.cast K).mul ((((Sine.const 5).add Sine.param).add
      ((Sine.const 2).mul hs)).pow d)
  have ht : Sine (fun _ (z : Fin 2 → ℝ) => curve l (z 0) none - 3) := by
    simpa using (hh none).sub (Sine.const 3)
  have hu := Sine.sum (F := fun i e z =>
    (weight K d e (fun j => g j z) * sin (g i z))^2) Finset.univ
    (fun i _ => (hw.mul ((hg i).sin (hz i))).pow 2)
  exact (((ht.pow 2).add ((hw.mul (hF g hg)).pow 2)).add hu).add
    ((((Sine.coord 1).pow 2).sub ((hg (some none)).pow 2)).pow 2)

theorem surface_continuous (hF : PolynomialSubst F) (K d e : ℕ) :
    Continuous (fun z : (Coordinates m → ℝ) × ℝ => surface K d F e z.1 z.2) := by
  have hs : Sine F := hF (fun i X => X i) Sine.coord
  have hv : Continuous (value K d F e) :=
    continuousOn_univ.mp ((value_sine hs.ring K d).analytic e).continuousOn
  change Continuous (fun z : (Coordinates m → ℝ) × ℝ =>
    value K d F e z.1 + (z.2^2 - (z.1 (some none)^2)^2)^2)
  fun_prop

theorem curve_approx (l : Coordinates m → ℕ) (hinj : Function.Injective l)
    (N : ℕ) (hN : ∀ i, l i < N) (X : Coordinates m → ℝ) (M : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R, M < R ∧ 0 < R ∧ dist (curve l R) X < δ := by
  obtain ⟨C,_,hap⟩ := approximate_harmonics l hinj N hN
  obtain ⟨T,hT⟩ := exists_gt (max (max M 1) (max ‖X‖ (C / δ)))
  rw [max_lt_iff,max_lt_iff,max_lt_iff] at hT
  obtain ⟨R,hR,hb⟩ := hap X T hT.1.2.le hT.2.1.le
  have hpos : 0 < T := zero_lt_one.trans hT.1.2
  refine ⟨R, hT.1.1.trans_le hR.1, hpos.trans_le hR.1, ?_⟩
  rw [dist_eq_norm]
  refine hb.trans_lt ((div_lt_iff₀ hpos).mpr ?_)
  rw [mul_comm]
  exact (div_lt_iff₀ hδ).mp hT.2.2

end Score


open Score

theorem bandScore_of_polynomial {U : ℕ → ℕ → Prop} {m : ℕ}
    (P : MvPolynomial (Fin 2 ⊕ Fin m) ℤ)
    (hrep : ∀ e n, U e n ↔ ∃ w, penaltyEval P e n w = 0) :
    ∃ H, BandScore U H := by
  obtain ⟨a,F,hF,hzero,hf⟩ := residual_exists P
  obtain ⟨C,hc,d,hl⟩ := hF.polyLip
  obtain ⟨K,hK⟩ := exists_nat_gt (2*C + 4)
  let l (i : Coordinates m) := (Fintype.equivFin _ i).val
  have hinj : Function.Injective l := Fin.val_injective.comp (Fintype.equivFin _).injective
  refine ⟨fun e x y => surface K d F e (curve l x) y, surface_sine hF l K d,
    fun _ _ _ => surface_nonneg, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    rw [curve_zero]
    exact surface_origin (hzero e)
  · intro e x y
    rw [curve_even]
  · intro e x y
    simp [surface]
  · intro e n hn x y hy
    by_contra! h
    obtain ⟨k,hk,rfl⟩ := surface_round hc hl hK hy h
    rw [hf] at hk
    exact hn ((hrep _ _).mpr ⟨fun i => k (some i),int_gap a hk⟩)
  · intro e n hn
    obtain ⟨w,hw⟩ := (hrep e n).mp hn
    let X := witness (code n w)
    have hx : surface K d F e X (π*n) < 1/4 := by
      refine surface_hit (k := code n w) ?_
      rw [hf,show residual P e (code n w) = 0 from hw,Int.cast_zero,mul_zero]
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
      ((surface_continuous hF K d e).continuousAt (x := (X,π*n))) _
      (sub_pos.mpr hx)
    refine ⟨δ,hδ,fun M => ?_⟩
    obtain ⟨R,hR,hR',hD⟩ := curve_approx l hinj (Fintype.card (Coordinates m))
      (fun i => (Fintype.equivFin _ i).isLt) X M hδ
    refine ⟨R,hR,hR',fun y hy => ?_⟩
    have h := hd (x := (curve l R, |y|)) (by
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq]
      exact ⟨hD,hy⟩)
    rw [Real.dist_eq,abs_lt] at h
    have h' : surface K d F e (curve l R) |y| < 1/4 :=
      (sub_lt_sub_iff_right _).mp h.2
    simp only [surface,sq_abs] at h'
    rw [curve_even]
    exact ⟨h',h'⟩

/-- The full horizontal-band score theorem. There is no multiplicity
hypothesis on the witnesses, and it also holds for label zero. -/
theorem bandScore {U : ℕ → ℕ → Prop} (h : Enumerable U) :
    ∃ H, BandScore U H := by
  obtain ⟨m, _, P, hp⟩ := OAI.SingleFold.main 2 (by decide) {a | U (a 0) (a 1)} h.vector
  have he : ∀ e n, U e n ↔ ∃ w, penaltyEval P e n w = 0 := by
    intro e n
    exact (hp ![e,n]).1
  exact bandScore_of_polynomial P he

end Plane
