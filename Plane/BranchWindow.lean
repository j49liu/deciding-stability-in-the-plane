import Plane.ReturnIndicial
import Plane.PoleProjectRoots

/-!
# Finite certificates for the indicial bound

The first nonzero row of the shifted coefficients gives the indicial
polynomial. A list of complex roots, certified by polynomial interpolation,
gives a natural number strictly above every possible real root.
-/

noncomputable section
namespace Plane.Branch
open Return.Indicial Finset Euler
open Focal.Exact (algebraicNames algebraic_range Known)
open Isolates.Level (read Shape)
open Isolates.Level.Project (Roots roots_re roots_exists)
open BlowupJet.Axis (Labels)

namespace JetWindow

def entry (m a T i j : ℕ) : ℝ :=
  if offset m a i ≤ j then read (Isolates.atIndex T i (j - offset m a i)).1 else 0

def First (m a T k : ℕ) :=
  k ≤ m*a ∧ (∀ i < m+1, ∀ j < k, entry m a T i j = 0) ∧
    ∃ i, i ≤ m ∧ entry m a T i k ≠ 0

def poly (m a T b k : ℕ) : Polynomial ℝ :=
  ∑ i ∈ range (m+1), Polynomial.C (entry m a T i k * read b ^ i) * factors a i

theorem shape (m a T b k : ℕ) : Shape m (poly m a T b k).eval := by
  refine ⟨_,?_,fun _ => rfl⟩
  unfold poly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  apply (Polynomial.natDegree_C_mul_le ..).trans
  rw [degree_factors]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

section
variable {m a T b k : ℕ} {c : ℕ → PowerSeries ℝ}
variable (ht : ∀ i ≤ m, ∀ j ≤ m*a, PowerSeries.coeff j (c i) =
  read (Isolates.atIndex T i j).1)

include ht in
theorem entry_eq {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m*a) :
    entry m a T i j = PowerSeries.coeff j (scaled m a c i) := by
  rw [scaled_coeff,entry]
  split
  · exact (ht i hi _ ((Nat.sub_le ..).trans hj)).symm
  · rfl

include ht in
theorem first_iff : First m a T k ↔ Window m a c k := by
  constructor
  · rintro ⟨hk,hz,i,hi,hn⟩
    refine ⟨hk,?_,i,hi,by rwa [← entry_eq ht hi hk]⟩
    intro l hl
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [← entry_eq ht hl (hj.le.trans hk)]
    exact hz l (Nat.lt_succ_of_le hl) j hj
  · intro w
    obtain ⟨i,hi,hn⟩ := w.hit
    refine ⟨w.bounded,?_,i,hi,by rwa [entry_eq ht hi w.bounded]⟩
    intro l hl j hj
    have hl' := Nat.le_of_lt_succ hl
    rw [entry_eq ht hl' (hj.le.trans w.bounded)]
    exact PowerSeries.X_pow_dvd_iff.mp (w.before _ hl') j hj

include ht in
theorem poly_eq (hk : k ≤ m*a) : poly m a T b k = indicial m a k c (read b) := by
  apply sum_congr rfl
  intro i hi
  rw [entry_eq ht (Nat.le_of_lt_succ (mem_range.mp hi)) hk]

end

section
variable {α : Type} [Primcodable α] {m a T b i j k N : α → ℕ} {L : α → Labels}

theorem entry_known (hm : Primrec m) (ha : Primrec a) (ht : Primrec T)
    (hi : Primrec i) (hj : Primrec j) :
    algebraicNames.Known (fun x => entry (m x) (a x) (T x) (i x) (j x)) := by
  have ho : Primrec (fun x => offset (m x) (a x) (i x)) :=
    Primrec.nat_add.comp (Primrec.nat_sub.comp hm hi) (Primrec.nat_mul.comp hi ha)
  have hu := Isolates.at_pr.comp (ht.pair (hi.pair (Primrec.nat_sub.comp hj ho)))
  exact Known.ite (Primrec.nat_le.comp ho hj) (Known.code _ (Primrec.fst.comp hu)) (Known.zero _)

theorem first_re (hm : Primrec m) (ha : Primrec a) (ht : Primrec T) (hk : Primrec k) :
    REPred (fun x => First (m x) (a x) (T x) (k x)) := by
  unfold First
  apply both (Primrec.nat_le.comp hk (Primrec.nat_mul.comp hm ha)).computablePred.to_re
  apply both
  · apply enum_all (Primrec.succ.comp hm)
    apply enum_all (hk.comp .fst)
    have hu := Primrec.fst.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
    exact (entry_known (hm.comp hu) (ha.comp hu) (ht.comp hu) (Primrec.snd.comp .fst)
      .snd).eq_re (Known.zero _)
  · apply enum_exists
    exact both (Primrec.nat_le.comp .snd (hm.comp .fst)).computablePred.to_re
      ((entry_known (hm.comp .fst) (ha.comp .fst) (ht.comp .fst) .snd
        (hk.comp .fst)).ne_re (Known.zero _))

theorem poly_known (hm : Primrec m) (ha : Primrec a) (ht : Primrec T)
    (hb : Primrec b) (hk : Primrec k) (hj : Primrec j) :
    algebraicNames.Known (fun x =>
      (poly (m x) (a x) (T x) (b x) (k x)).eval (j x : ℝ)) := by
  simp only [poly,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    factors,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_X]
  apply Known.sum (Primrec.succ.comp hm)
  apply ((entry_known (hm.comp .fst) (ha.comp .fst) (ht.comp .fst) .snd
    (hk.comp .fst)).mul ((Known.code _ (hb.comp .fst)).pow .snd)).mul
  apply Known.product .snd
  have hu := Primrec.fst.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  exact (Known.nat _ (hj.comp hu)).add
    ((Known.nat _ .snd).mul ((Known.nat _ (ha.comp hu)).sub (Known.one _)))

theorem above_re (hl : Primrec L) (hn : Primrec N) :
    REPred (fun x => ∀ r ∈ L x, read r.1 < (N x : ℝ)) := by
  have hp : Primrec (fun x : α × ℕ => (L x.1).getD x.2 (0,0)) :=
    (Primrec.list_getD (0,0)).comp (hl.comp .fst) .snd
  apply (enum_all (P := fun x i => read ((L x).getD i (0,0)).1 < (N x : ℝ))
    (Primrec.list_length.comp hl)
    ((Known.code algebraicNames (Primrec.fst.comp hp)).lt_re
      (Known.nat _ (hn.comp .fst)))).of_eq
  intro x
  constructor
  · intro h r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    simpa only [List.getD_eq_getElem _ _ hi] using h i hi
  · intro h i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)

end

theorem poly_alg (m a T b k j : ℕ) : IsAlgebraic ℚ ((poly m a T b k).eval (j:ℝ)) := by
  obtain ⟨g,_,hg⟩ := poly_known (α := ℕ) (.const m) (.const a) (.const T)
    (.const b) (.const k) .id
  exact (algebraic_range _).mp ⟨g j,hg j⟩

end JetWindow
open JetWindow

def Check (m a T b N : ℕ) :=
  m ≤ N ∧ ∃ k : ℕ, First m a T k ∧
    ∃ L : Labels, Roots m (poly m a T b k).eval L ∧ ∀ r ∈ L, read r.1 < (N:ℝ)


theorem check_family_re {α : Type} [Primcodable α] {m a T b N : α → ℕ}
    (hm : Primrec m) (ha : Primrec a) (ht : Primrec T) (hb : Primrec b) (hn : Primrec N) :
    REPred (fun x => Check (m x) (a x) (T x) (b x) (N x)) := by
  unfold Check
  apply both (Primrec.nat_le.comp hm hn).computablePred.to_re
  apply enum_exists
  apply both (first_re (hm.comp .fst) (ha.comp .fst) (ht.comp .fst) .snd)
  apply enum_exists
  have hu := Primrec.fst.comp (Primrec.fst (α := α × ℕ) (β := Labels))
  apply both _ (above_re .snd (hn.comp hu))
  apply roots_re (hm.comp hu) _ .snd
  have hv := hu.comp (Primrec.fst (β := ℕ))
  exact poly_known (hm.comp hv) (ha.comp hv) (ht.comp hv) (hb.comp hv)
    (Primrec.snd.comp (Primrec.fst.comp .fst)) .snd

theorem check_re :
    REPred (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => Check x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have h := Primrec.snd (α := ℕ) (β := ℕ × ℕ × ℕ × ℕ)
  have h' := Primrec.snd.comp h
  have h'' := Primrec.snd.comp h'
  exact check_family_re .fst (Primrec.fst.comp h) (Primrec.fst.comp h')
    (Primrec.fst.comp h'') (Primrec.snd.comp h'')

variable {m a T b N : ℕ}

theorem bound_sound {c : ℕ → PowerSeries ℝ} {f u : PowerSeries ℝ}
    (h : Relation m a c u f) (hv : PowerSeries.constantCoeff u = read b)
    (ht : ∀ i ≤ m, ∀ j ≤ m*a, PowerSeries.coeff j (c i) = read (Isolates.atIndex T i j).1)
    (hc : Check m a T b N) (hz : ∀ j < N, PowerSeries.coeff j f = 0) : f = 0 := by
  obtain ⟨hm,k,hk,L,hr,hn⟩ := hc
  have w := (first_iff ht).mp hk
  apply PowerSeries.ext
  intro j
  rw [map_zero]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < N
    · exact hz j hj
    by_contra hne
    have hroot := w.root h (hm.trans (le_of_not_gt hj))
      (PowerSeries.X_pow_dvd_iff.mpr ih) hne
    rw [Polynomial.IsRoot,hv,← poly_eq ht w.bounded] at hroot
    obtain ⟨r,hL,he,_⟩ := (hr.iff (shape m a T b k) _).mp hroot
    exact hj (by exact_mod_cast he.trans_lt (hn r hL))

theorem bound_complete (c : ℕ → PowerSeries ℝ) (hm : c m = 1) (h0 : read b ≠ 0)
    (ht : ∀ i ≤ m, ∀ j ≤ m*a, PowerSeries.coeff j (c i) = read (Isolates.atIndex T i j).1) :
    ∃ N, Check m a T b N := by
  obtain ⟨k,w⟩ := first_window hm a
  have hne : ∃ x, (poly m a T b k).eval x ≠ 0 := by
    by_contra! h
    apply w.nonzero h0
    rw [← poly_eq ht w.bounded]
    apply Polynomial.funext
    intro x
    rw [h,Polynomial.eval_zero]
  obtain ⟨L,hr⟩ := roots_exists (shape m a T b k) (poly_alg m a T b k) hne
  obtain ⟨s,_,hs⟩ := exists_max_image (insert (0,0) L.toFinset)
    (fun r => read r.1) (insert_nonempty ..)
  obtain ⟨N,hN⟩ := exists_nat_gt (read s.1)
  refine ⟨max m N,le_max_left ..,k,(first_iff ht).mpr w,L,hr,fun r hL => ?_⟩
  exact (hs r (mem_insert_of_mem (List.mem_toFinset.mpr hL))).trans_lt
    (hN.trans_le (by exact_mod_cast le_max_right m N))

end Plane.Branch
