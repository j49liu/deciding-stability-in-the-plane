import Plane.EuclidGaps

/-! # Computing the halting set from any Euclidean distance name

The center query distinguishes the two cases for the set and its
complement. The frontier test takes a finite conjunction along the
horizontal segment at the designated height.
-/

noncomputable section
namespace Plane.Distance.Euclid
open Scalar Numeric Rates Euler.Net Metric

private def index (j i : ℕ) :=
  Encodable.encode (rat i 8000, natQ (Escape.Heights.b j))

private theorem index_pr : Primrec₂ index :=
  (Primrec.encode.comp ((rat_pr.comp .snd (.const 8000)).pair
    (natQ_pr.comp (Escape.Heights.b_primrec.comp .fst)))).to₂

private theorem point_index (j i : ℕ) : pt (index j i) = Escape.point j (i/8000) := by
  unfold pt index
  rw [unpack_encode]
  simp [Escape.point]

variable {d : Pt → ℝ}

private def answer (q : Name d) (j i : ℕ) := q.1 (Nat.pair (index j i) 7999)

private theorem answer_alg :
    Algorithm (fun q : Name d => q.1) (fun q (z : ℕ × ℕ) => answer q z.1 z.2) :=
  Algorithm.query.many_one (Primrec₂.natPair.comp (index_pr.comp .fst .snd) (.const 7999))

private theorem error (q : Name d) (j i : ℕ) :
    |(answer q j i : ℝ)/8000 - d (Escape.point j (i/8000))| ≤ 1/4000 := by
  have h := q.2 (index j i) 7999
  rw [point_index] at h
  norm_num [answer] at h ⊢
  exact h

private theorem finish {f : Name d → ℕ → Bool}
    (hf : Algorithm (fun q : Name d => q.1) f)
    (hh : ∀ q j, Machine.Predicate j ↔ f q j = true) : ComputesHalting d := by
  apply (hf.map (Primrec.cond .id (.const (1:ℕ)) (.const 0))).of_eq
  intro q j
  rw [bit]
  by_cases hj : Machine.Predicate j
  · simp [hj,(hh q j).mp hj]
  · simp [hj,Bool.eq_false_iff.mpr (mt (hh q j).mpr hj)]

private theorem small (n : ℕ) : (n:ℝ)/8000 < 1/2000 ↔ n < 4 := by
  rw [div_lt_iff₀ (by norm_num)]
  norm_num

private theorem large (n : ℕ) : 1/2000 < (n:ℝ)/8000 ↔ 4 < n := by
  rw [lt_div_iff₀ (by norm_num)]
  norm_num

private def scan (q : Name d) (j n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ok => ok && decide (4 < answer q j i)) n

private theorem scan_alg :
    Algorithm (fun q : Name d => q.1) (fun q (z : ℕ × ℕ) => scan q z.1 z.2) := by
  have step : Algorithm (fun q : Name d => q.1) (fun q (z : ℕ × ℕ × Bool) =>
      z.2.2 && decide (4 < answer q z.1 z.2.1)) := by
    have h := (answer_alg (d := d)).many_one (Primrec.fst.pair (Primrec.fst.comp
      (Primrec.snd (β := ℕ × Bool))))
    exact ((Algorithm.snd.comp .snd).pair
      (h.map (Primrec.nat_lt.comp (.const 4) .id).decide)).map Primrec.and
  exact (Algorithm.const true).loop step

private theorem scan_spec (q : Name d) (j n : ℕ) :
    scan q j n = true ↔ ∀ i < n, 4 < answer q j i := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    change (scan q j n && decide (4 < answer q j n)) = true ↔ _
    rw [Bool.and_eq_true,decide_eq_true_eq,ih,Nat.forall_lt_succ_right]

variable {H : Escape.Formula} {M e : ℕ} (a : Escape.Fixed H M e)
include a

theorem basin_lower : ComputesHalting (distance (region H M e)) := by
  refine finish ((answer_alg.many_one (Primrec.id.pair (.const 192000))).map
    (Primrec.nat_lt.comp .id (.const 4)).decide) ?_
  intro q j
  have h := error q j 192000
  norm_num at h
  simp only [decide_eq_true_eq,← small,id]
  rw [abs_le] at h
  constructor
  · intro hj
    linarith [((gap a j).1 hj).1]
  · intro hr
    by_contra hj
    linarith [((gap a j).2 hj).1]

theorem complement_lower : ComputesHalting (distance (region H M e)ᶜ) := by
  refine finish ((answer_alg.many_one (Primrec.id.pair (.const 192000))).map
    (Primrec.nat_lt.comp (.const 4) .id).decide) ?_
  intro q j
  have h := error q j 192000
  norm_num at h
  simp only [decide_eq_true_eq,← large,id]
  rw [abs_le] at h
  constructor
  · intro hj
    linarith [((gap a j).1 hj).2]
  · intro hr
    by_contra hj
    linarith [((gap a j).2 hj).2]

theorem frontier_lower : ComputesHalting (distance (frontier (region H M e))) := by
  refine finish (scan_alg.many_one (Primrec.id.pair (.const (192000+1)))) ?_
  intro q j
  rw [scan_spec]
  simp only [Nat.lt_succ_iff,← large,id]
  constructor
  · intro hj i _
    linarith [abs_le.mp (error q j i),frontier_gap a hj (i/8000)]
  · intro hr
    by_contra hj
    obtain ⟨i,hi,hd⟩ := frontier_hit a hj
    linarith [hr i hi,(abs_le.mp (error q j i)).2]

end Plane.Distance.Euclid
