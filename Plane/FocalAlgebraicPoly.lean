import Plane.FocalRational

/-! # Sparse rational polynomials and interval certificates on positive intervals -/
noncomputable section
namespace Plane.Focal.Alg
open _root_.Scalar.Numeric Polynomial Set Filter Topology

abbrev Poly := List (ℕ × QCode)

def castQ (q : QCode) : ℚ := (q.1 - (q.2.1:ℚ)) / (q.2.2 + 1)
def codeQ (q : ℚ) : QCode := (q.num.toNat,(-q.num).toNat,q.den-1)

@[simp] theorem real_castQ (q : QCode) : (castQ q:ℝ) = val q := by
  simp [castQ,val]

@[simp] theorem castQ_code (q : ℚ) : castQ (codeQ q) = q := by
  have he := congrArg (Int.cast : ℤ → ℚ) (Int.toNat_sub_toNat_neg q.num)
  push_cast at he
  simp only [codeQ,castQ,he,Nat.cast_pred q.den_pos,sub_add_cancel]
  exact Rat.num_div_den q

@[simp] theorem val_codeQ (q : ℚ) : val (codeQ q) = q := by rw [← real_castQ,castQ_code]

def poly (p : Poly) : ℚ[X] :=
  (p.map (fun t => C (castQ t.2) * X ^ t.1)).sum

def atR (p : Poly) (x : ℝ) := aeval x (poly p)

@[simp] theorem atR_nil (x : ℝ) : atR [] x = 0 := by simp [atR,poly]

@[simp] theorem atR_cons (t : ℕ × QCode) (p : Poly) (x : ℝ) :
    atR (t::p) x = val t.2 * x^t.1 + atR p x := by simp [atR,poly]

theorem poly_surj (p : ℚ[X]) : ∃ c, poly c = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hq
    exact ⟨a++b,by simp [poly]⟩
  | monomial i c => exact ⟨[(i,codeQ c)],by simp [poly,C_mul_X_pow_eq_monomial]⟩

def weight (p : Poly) := (p.map Prod.fst).sum

lemma degree (p : Poly) : (poly p).natDegree ≤ weight p := by
  induction p with
  | nil => simp [poly,weight]
  | cons t p ih =>
    rw [show poly (t::p) = C (castQ t.2)*X^t.1 + poly p by simp [poly],
      show weight (t::p) = t.1 + weight p by simp [weight]]
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.le_add_right _ _)))
      (ih.trans (Nat.le_add_left _ _)))

def der (p : Poly) : Poly :=
  p.map (fun t => (t.1-1,mulQ t.2 (natQ t.1)))

lemma poly_der (p : Poly) : poly (der p) = derivative (poly p) := by
  have he (n : ℕ) (c : QCode) : castQ (mulQ c (natQ n)) = castQ c * n := by
    apply Rat.cast_injective (α := ℝ)
    simp
  induction p with
  | nil => simp [poly,der]
  | cons t p ih =>
    rw [show poly (t::p) = C (castQ t.2)*X^t.1 + poly p by simp [poly],
      map_add,derivative_C_mul_X_pow,← ih]
    simp [der,poly,he]

theorem atR_deriv (p : Poly) (x : ℝ) : HasDerivAt (atR p) (atR (der p) x) x := by
  unfold atR

  simpa only [poly_der,aeval_def,derivative_map,eval_map] using
    ((poly p).map (algebraMap ℚ ℝ)).hasDerivAt x

theorem cont (p : Poly) : Continuous (atR p) :=
  continuous_iff_continuousAt.mpr (fun x => (atR_deriv p x).continuousAt)

/-- Endpoint interval evaluation. Reversing endpoints gives the upper bound. -/
def low (p : Poly) (l r : ℝ) :=
  (p.map (fun t => if val t.2 < 0 then val t.2 * r^t.1 else val t.2 * l^t.1)).sum

@[simp] theorem low_self (p : Poly) (x : ℝ) : low p x x = atR p x := by
  induction p with
  | nil => simp [low]
  | cons t p ih => simp [low] at ih ⊢; rw [ih]

lemma low_cont (p : Poly) : Continuous (fun z : ℝ × ℝ => low p z.1 z.2) := by
  induction p with
  | nil => exact continuous_const
  | cons t p ih =>
    simp only [low,List.map_cons,List.sum_cons] at ih ⊢
    split_ifs <;> exact Continuous.add (by fun_prop) ih

lemma enclosure (p : Poly) {l x r : ℝ} (hl : 0 < l) (hx : x ∈ Icc l r) :
    low p l r ≤ atR p x ∧ atR p x ≤ low p r l := by
  induction p with
  | nil => simp [low]
  | cons t p ih =>
    have h₁ := pow_le_pow_left₀ hl.le hx.1 t.1
    have h₂ := pow_le_pow_left₀ (hl.le.trans hx.1) hx.2 t.1
    rw [atR_cons]
    simp only [low,List.map_cons,List.sum_cons] at ih ⊢
    split_ifs with h
    · exact ⟨add_le_add (mul_le_mul_of_nonpos_left h₂ h.le) ih.1,
        add_le_add (mul_le_mul_of_nonpos_left h₁ h.le) ih.2⟩
    · exact ⟨add_le_add (mul_le_mul_of_nonneg_left h₁ (not_lt.mp h)) ih.1,
        add_le_add (mul_le_mul_of_nonneg_left h₂ (not_lt.mp h)) ih.2⟩

end Plane.Focal.Alg
