import Plane.BlowupJetChain
import Plane.BlowupJetRatio

/-! # The actual Jacobian and its two real eigenvalues -/
noncomputable section
namespace Plane.BlowupJet.Eigen
open AlgebraicSeries Euler.Net Polynomial

variable {F : LocalMap} {A : JetData}

theorem origin (h : HasFPowerSeriesAt F (series A) 0) : F 0 = A (0,0) := by
  rw [← h.coeff_zero (fun _ => 0),diagonal]
  simp [term]

theorem derivative (h : HasFPowerSeriesAt F (series A) 0) (z : Pt) :
    fderiv ℝ F 0 z = z 1 • A (0,1) + z 0 • A (1,0) := by
  rw [h.hasFDerivAt.fderiv]
  change series A 1 (fun _ => z) = _
  simp [diagonal,Fin.sum_univ_two,term]

def tr (v w : Pt) := v 0 + w 1
def det (v w : Pt) := v 0 * w 1 - w 0 * v 1

def linear (F : LocalMap) : Module.End ℝ Pt := (fderiv ℝ F 0).toLinearMap

theorem charpoly (h : HasFPowerSeriesAt F (series A) 0) :
    (linear F).charpoly = X^2 - C (tr (A (1,0)) (A (0,1))) * X + C (det (A (1,0)) (A (0,1))) := by
  have ht (i j : Fin 2) : LinearMap.toMatrix' (linear F) i j =
      (if j = 0 then A (1,0) else A (0,1)) i := by
    rw [LinearMap.toMatrix'_apply]
    change fderiv ℝ F 0 (Pi.single j 1) i = _
    rw [derivative h]
    fin_cases j <;> simp
  have he := Matrix.charpoly_toLin' (LinearMap.toMatrix' (linear F))
  rw [Matrix.toLin'_toMatrix',Matrix.charpoly_fin_two,Matrix.trace_fin_two,Matrix.det_fin_two] at he
  simpa [ht,tr,det] using he

def RealPair (t d l m : ℝ) := l ≤ m ∧ l+m = t ∧ l*m = d

def Spectrum (F : LocalMap) (l m : ℝ) :=
  l ≤ m ∧ (linear F).charpoly = (X - C l) * (X - C m)

theorem spectrum_iff (h : HasFPowerSeriesAt F (series A) 0) (l m : ℝ) :
    Spectrum F l m ↔ RealPair (tr (A (1,0)) (A (0,1))) (det (A (1,0)) (A (0,1))) l m := by
  rw [Spectrum,RealPair,charpoly h]
  refine and_congr_right fun _ => ?_
  constructor
  · intro he
    have h₀ := congrArg (eval 0) he
    have h₁ := congrArg (eval 1) he
    simp at h₀ h₁
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨ht,hd⟩
    rw [← ht,← hd,map_add,map_mul]
    ring

theorem Spectrum.eigen {l m : ℝ} (h : Spectrum F l m) (x : ℝ) :
    (linear F).HasEigenvalue x ↔ x = l ∨ x = m := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,h.2]
  simp [IsRoot,sub_eq_zero]

def At (P : ℝ → ℝ → Prop) (F : LocalMap) :=
  ∃ l m, Spectrum F l m ∧ P l m

def Reduced (F : LocalMap) :=
  ∃ l m, (linear F).HasEigenvalue l ∧ (linear F).HasEigenvalue m ∧
    l ≠ m ∧ m ≠ 0 ∧ ¬ PositiveRational (l/m)

theorem reduced_iff (h : HasFPowerSeriesAt F (series A) 0) :
    Reduced F ↔ At Allowed F := by
  constructor
  · rintro ⟨l,m,hl,hm,hne,hn,hp⟩
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,charpoly h] at hl hm
    simp only [IsRoot,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at hl hm
    have hu : l+m = tr (A (1,0)) (A (0,1)) := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (l-m)*(l+m-tr (A (1,0)) (A (0,1))) = 0 by linarith)).resolve_left
      exact sub_ne_zero.mpr hne
    have hv : l*m = det (A (1,0)) (A (0,1)) := by
      rw [← hu] at hl
      linarith
    rcases le_total l m with he|he
    · exact ⟨l,m,(spectrum_iff h _ _).mpr ⟨he,hu,hv⟩,hne,hp⟩
    · exact ⟨m,l,(spectrum_iff h _ _).mpr
        ⟨he,by rw [add_comm,hu],by rw [mul_comm,hv]⟩,Allowed.symm ⟨hne,hp⟩⟩
  · rintro ⟨l,m,hs,hp⟩
    have hl := (hs.eigen l).mpr (.inl rfl)
    have hm := (hs.eigen m).mpr (.inr rfl)
    by_cases h0 : m = 0
    · exact ⟨m,l,hm,hl,hp.1.symm,fun he => hp.1 (he.trans h0.symm),hp.symm.2⟩
    · exact ⟨l,m,hl,hm,hp.1,h0,hp.2⟩

end Plane.BlowupJet.Eigen
