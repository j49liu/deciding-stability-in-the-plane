import Plane.BlowupJetTests

/-!
# Rationality certificates for real algebraic numbers

For an irrational algebraic number, clear denominators to obtain an
algebraic integer strictly between two successive integers. A monic
polynomial and the two strict inequalities certify irrationality.
-/
noncomputable section
namespace Plane.BlowupJet.Eigen
open Polynomial Focal.Exact Euler

abbrev ZCode := ℕ × ℕ
def integer (z : ZCode) := (z.1 : ℤ) - z.2
def writeInt (k : ℤ) : ZCode := (k.toNat,(-k).toNat)

@[simp] theorem read_write (k : ℤ) : integer (writeInt k) = k :=
  Int.toNat_sub_toNat_neg k

def monicValue (l : List ZCode) (x : ℝ) :=
  x ^ l.length + ∑ i ∈ Finset.range l.length, (integer (l.getD i (0,0)) : ℝ) * x ^ i

theorem integral_iff (x : ℝ) :
    IsIntegral ℤ x ↔ ∃ l, monicValue l x = 0 := by
  constructor
  · rintro ⟨p,hp,he⟩
    let l := List.ofFn fun i : Fin p.natDegree => writeInt (p.coeff i)
    refine ⟨l,?_⟩
    change aeval x p = 0 at he
    rw [aeval_eq_sum_range,Finset.sum_range_succ,hp.coeff_natDegree,one_smul,add_comm] at he
    rw [monicValue,show l.length = p.natDegree by simp [l]]
    refine Eq.trans (congrArg (_ + ·) (Finset.sum_congr rfl ?_)) he
    intro i hi
    have h : i < l.length := by simpa [l] using hi
    rw [List.getD_eq_getElem _ _ h]
    simp [l,zsmul_eq_mul]
  · rintro ⟨l,he⟩
    let f := fun i => C (integer (l.getD i (0,0))) * X ^ i
    refine ⟨X^l.length + ∑ i ∈ Finset.range l.length, f i,monic_X_pow_add ?_,?_⟩
    · refine (degree_sum_le _ f).trans_lt ((Finset.sup_lt_iff (by simp)).mpr ?_)
      intro i hi
      exact (degree_C_mul_X_pow_le i _).trans_lt (by simpa using hi)
    · change aeval x (X^l.length + ∑ i ∈ Finset.range l.length, f i) = 0
      simpa [f,monicValue] using he

theorem irrational_iff {x : ℝ} (hx : IsAlgebraic ℚ x) :
    Irrational x ↔ ∃ m k : ZCode, IsIntegral ℤ ((integer m:ℝ)*x) ∧
        (integer k:ℝ) < (integer m:ℝ)*x ∧ (integer m:ℝ)*x < (integer k:ℝ)+1 := by
  constructor
  · intro hi
    obtain ⟨m,ht⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) x hx.isIntegral
    have hm : (m:ℤ) ≠ 0 := nonZeroDivisors.ne_zero m.property
    change IsIntegral ℤ ((m:ℤ) • x) at ht
    rw [zsmul_eq_mul] at ht
    refine ⟨writeInt m,writeInt ⌊((m:ℤ):ℝ)*x⌋,?_⟩
    simp only [read_write]
    exact ⟨ht,(Int.floor_le _).lt_of_ne ((hi.intCast_mul hm).ne_int _).symm,Int.lt_floor_add_one _⟩
  · rintro ⟨m,k,h,h₁,h₂⟩ ⟨q,rfl⟩
    have hs : IsIntegral ℤ ((integer m : ℚ)*q) :=
      (isIntegral_algebraMap_iff (B := ℝ)).mp (by simpa using h)
    obtain ⟨t,ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hs
    have he : (t:ℝ) = (integer m:ℝ) * (q:ℝ) := by exact_mod_cast ht
    rw [← he] at h₁ h₂
    have ha : integer k < t := by exact_mod_cast h₁
    have hb : t < integer k + 1 := by exact_mod_cast h₂
    omega

theorem rational_iff (x : ℝ) :
    ¬ Irrational x ↔ ∃ m k : ZCode, (integer m:ℝ) ≠ 0 ∧ x * (integer m:ℝ) = (integer k:ℝ) := by
  rw [irrational_iff_ne_rational]
  push Not
  constructor
  · rintro ⟨a,b,hb,he⟩
    refine ⟨writeInt b,writeInt a,?_⟩
    simp only [read_write]
    have h : (b:ℝ) ≠ 0 := by exact_mod_cast hb
    exact ⟨h,(eq_div_iff h).mp he⟩
  · rintro ⟨b,a,hb,he⟩
    exact ⟨_,_,by exact_mod_cast hb,(eq_div_iff hb).mpr he⟩

end Plane.BlowupJet.Eigen
