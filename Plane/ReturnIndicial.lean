import Mathlib

/-!
# The indicial polynomial for a singular implicit restriction

After restriction to the graph, the derivation is X^a u d/dX.
We allow a = 0. To avoid negative exponents, shift all orders by m.
A coefficient that occurs before its permitted offset is automatically zero.
-/

noncomputable section
namespace Plane.Return.Indicial
open PowerSeries Finset

variable {K : Type*} [Field K]

lemma lead_mul {n k : ℕ} {f g : PowerSeries K}
    (hf : X ^ n ∣ f) (hg : X ^ k ∣ g) :
    X ^ (n+k) ∣ f*g ∧ coeff (n+k) (f*g) = coeff n f * coeff k g := by
  obtain ⟨p,rfl⟩ := hf
  obtain ⟨q,rfl⟩ := hg
  have he : X ^ n * p * (X ^ k * q) = X ^ (n+k) * (p*q) := by rw [pow_add]; ring
  rw [he]
  have h (d : ℕ) (r : PowerSeries K) : coeff d (X ^ d * r) = constantCoeff r := by
    simpa [coeff_zero_eq_constantCoeff] using coeff_X_pow_mul r d 0
  exact ⟨dvd_mul_right _ _,by simp only [h,map_mul]⟩

def step (a : ℕ) (u f : PowerSeries K) := X ^ a * u * derivative f

theorem lead_step {a n : ℕ} {u f : PowerSeries K} (hf : X ^ (n+1) ∣ f) :
    X ^ (a+n) ∣ step a u f ∧
    coeff (a+n) (step a u f) = constantCoeff u * (coeff (n+1) f * (n+1 : K)) := by
  have h : X ^ n ∣ derivative f := by
    rw [X_pow_dvd_iff]
    intro j hj
    rw [coeff_derivative,(X_pow_dvd_iff.mp hf) _ (Nat.succ_lt_succ hj),zero_mul]
  have hu : coeff a (X ^ a * u) = constantCoeff u := by
    simpa [coeff_zero_eq_constantCoeff] using coeff_X_pow_mul u a 0
  simpa only [step,hu,coeff_derivative] using
    lead_mul (dvd_mul_right (X ^ a) u) h

/-- For K = n+m, iteration i has order at least n+offset m a i. -/
def offset (m a i : ℕ) := m - i + i*a

def factors (a i : ℕ) : Polynomial K :=
  ∏ j ∈ range i, (Polynomial.X + Polynomial.C ((j : K) * ((a : K) - 1)))

theorem lead_iterate {a n m : ℕ} {u f : PowerSeries K} (hf : X ^ (n+m) ∣ f)
    (i : ℕ) (hi : i ≤ m) :
    X ^ (n + offset m a i) ∣ (step a u)^[i] f ∧
      coeff (n + offset m a i) ((step a u)^[i] f) =
      coeff (n+m) f * constantCoeff u ^ i * (factors a i).eval (n+m : K) := by
  induction i with
  | zero => simpa [offset,factors]
  | succ i ih =>
    have h := ih (by omega)
    let k := n + (m - (i+1)) + i*a
    have hold : n + offset m a i = k+1 := by unfold k offset; omega
    have hnew : n + offset m a (i+1) = a+k := by unfold k offset; rw [Nat.succ_mul]; omega
    rw [hold] at h
    have he : (k : K)+1 = (n+m : K) + (i : K) * ((a : K)-1) := by
      unfold k
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub hi]
      push_cast
      ring
    rw [hnew,Function.iterate_succ_apply']
    obtain ⟨h1,h2⟩ := lead_step (a := a) (u := u) h.1
    refine ⟨h1,?_⟩
    rw [h2,h.2,he,pow_succ]
    simp only [factors,prod_range_succ,Polynomial.eval_mul,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_C]
    ring


variable {m a k : ℕ} {u f : PowerSeries K} {c : ℕ → PowerSeries K}

def scaled (m a : ℕ) (c : ℕ → PowerSeries K) (i : ℕ) :=
  X ^ offset m a i * c i

structure Window (m a : ℕ) (c : ℕ → PowerSeries K) (k : ℕ) : Prop where
  bounded : k ≤ m*a
  before : ∀ i ≤ m, X ^ k ∣ scaled m a c i
  hit : ∃ i ≤ m, coeff k (scaled m a c i) ≠ 0

theorem first_window (hc : c m = 1) (a : ℕ) : ∃ k, Window m a c k := by
  classical
  let W (k : ℕ) := ∃ i ≤ m, coeff k (scaled m a c i) ≠ 0
  have he : W (m*a) := ⟨m,le_rfl,by simp [scaled,offset,hc,coeff_X_pow]⟩
  have hx : ∃ k, W k := ⟨_,he⟩
  refine ⟨Nat.find hx,Nat.find_min' hx he,fun i hi => ?_,Nat.find_spec hx⟩
  rw [X_pow_dvd_iff]
  exact fun j hj => by_contra fun hn => Nat.find_min hx hj ⟨i,hi,hn⟩

theorem scaled_coeff (m a i k : ℕ) (c : ℕ → PowerSeries K) :
    coeff k (scaled m a c i) =
      if offset m a i ≤ k then coeff (k - offset m a i) (c i) else 0 := by
  split
  next h =>
    simpa only [scaled,Nat.sub_add_cancel h] using coeff_X_pow_mul (c i) (offset m a i) (k-offset m a i)
  next h => exact (X_pow_dvd_iff.mp (dvd_mul_right (X ^ offset m a i) (c i))) k (lt_of_not_ge h)

def indicial (m a k : ℕ) (c : ℕ → PowerSeries K) (v : K) : Polynomial K :=
  ∑ i ∈ range (m+1), Polynomial.C (coeff k (scaled m a c i) * v ^ i) * factors a i

theorem degree_factors (a i : ℕ) : (factors (K := K) a i).natDegree = i := by
  unfold factors
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_add_C _)]
  simp only [Polynomial.natDegree_X_add_C]
  simp

theorem factors_monic (a i : ℕ) : (factors (K := K) a i).Monic := by
  unfold factors
  exact Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _

theorem Window.nonzero (w : Window m a c k) {v : K} (hv : v ≠ 0) :
    indicial m a k c v ≠ 0 := by
  classical
  let T := (range (m+1)).filter fun i => coeff k (scaled m a c i) ≠ 0
  obtain ⟨i,hi,hz⟩ := w.hit
  have ht : T.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hz⟩⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image T id ht
  have hdeg : (factors (K := K) a j).coeff j = 1 := by
    simpa [degree_factors] using (factors_monic (K := K) a j).coeff_natDegree
  intro he
  have h := congrArg (fun p : Polynomial K => p.coeff j) he
  unfold indicial at h
  rw [Polynomial.finsetSum_coeff,sum_eq_single_of_mem j (mem_filter.mp hj).1,Polynomial.coeff_zero,
    Polynomial.coeff_C_mul,hdeg,mul_one] at h
  · exact mul_ne_zero (mem_filter.mp hj).2 (pow_ne_zero _ hv) h
  · intro l hl hn
    rw [Polynomial.coeff_C_mul]
    by_cases ht : coeff k (scaled m a c l) = 0
    · rw [ht,zero_mul,zero_mul]
    have hlt : l < j := lt_of_le_of_ne (hmax l (mem_filter.mpr ⟨hl,ht⟩)) hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [degree_factors]; exact hlt),mul_zero]

/-- The monic relation is an identity of actual formal power series.
No leading-term cancellation is assumed. -/
def Relation (m a : ℕ) (c : ℕ → PowerSeries K) (u f : PowerSeries K) :=
  ∑ i ∈ range (m+1), c i * (step a u)^[i] f = 0

theorem Window.cancellation (w : Window m a c k) (h : Relation m a c u f)
    {n : ℕ} (hf : X ^ (n+m) ∣ f) :
    coeff (n+m) f * (indicial m a k c (constantCoeff u)).eval (n+m : K) = 0 := by
  have he := congrArg (coeff (k+n)) h
  simp only [map_sum,map_zero] at he
  unfold indicial
  rw [Polynomial.eval_finsetSum,mul_sum,← he]
  apply sum_congr rfl
  intro i hi
  have hil : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  have hd := lead_iterate (a := a) (u := u) hf i hil
  have hl := (lead_mul (w.before _ hil) hd.1).2
  rw [← add_assoc,scaled,mul_assoc,coeff_X_pow_mul,hd.2] at hl
  rw [hl,Polynomial.eval_mul,Polynomial.eval_C,scaled]
  ring


theorem Window.root (w : Window m a c k) (h : Relation m a c u f)
    {j : ℕ} (hj : m ≤ j) (hf : X ^ j ∣ f) (hne : coeff j f ≠ 0) :
    (indicial m a k c (constantCoeff u)).IsRoot (j : K) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Polynomial.IsRoot,Nat.cast_add]
  exact (mul_eq_zero.mp (w.cancellation h hf)).resolve_left hne

/-- An explicit jet length. The bound depends on the monic relation and
the unit's constant coefficient, not on the order of the tested series. -/
def cutoff (m : ℕ) (p : Polynomial ℝ) := max m ⌈(p.cauchyBound : ℝ)⌉₊

theorem Window.zero_iff {c : ℕ → PowerSeries ℝ} {u f : PowerSeries ℝ}
    (w : Window m a c k) (h : Relation m a c u f) (hu : constantCoeff u ≠ 0) :
    f = 0 ↔ ∀ j < cutoff m (indicial m a k c (constantCoeff u)), coeff j f = 0 := by
  refine ⟨fun hf _ _ => by simp [hf],fun hz => ?_⟩
  let p := indicial m a k c (constantCoeff u)
  apply PowerSeries.ext
  intro j
  rw [map_zero]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < cutoff m p
    · exact hz j hj
    have hle : max m ⌈(p.cauchyBound : ℝ)⌉₊ ≤ j := le_of_not_gt hj
    by_contra hne
    have hr := w.root h ((le_max_left ..).trans hle) (X_pow_dvd_iff.mpr ih) hne
    have hb : ‖(j : ℝ)‖₊ < p.cauchyBound := hr.norm_lt_cauchyBound (w.nonzero hu)
    have hlt : (j : ℝ) < (p.cauchyBound : ℝ) := by
      simpa using (show (‖(j : ℝ)‖₊ : ℝ) < (p.cauchyBound : ℝ) from hb)
    exact (Nat.not_lt_of_ge ((le_max_right ..).trans hle))
      (by exact_mod_cast hlt.trans_le (Nat.le_ceil _))

end Plane.Return.Indicial
