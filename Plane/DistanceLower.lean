import Rates.Oracle
import Plane.ScoreDistance
import Plane.NetPoints

/-!
# Computing the halting predicate from distance names

One query at a designated point suffices for the basin and its complement.
For the frontier we query every point of the horizontal mesh from 0 to 24.
The three algorithms use only precision parameter 7999.
-/

noncomputable section
namespace Plane.Distance
open Scalar Numeric Rates Euler.Net Metric

/-- A name returns an approximate numerator at the coded point and precision. -/
def Name (d : Pt → ℝ) := {q : ℕ → ℕ // ∀ i p : ℕ,
  |(q (Nat.pair i p) : ℝ)/(p+1) - d (pt i)| ≤ 2/(p+1)}

/-- A single oracle program works uniformly for all names of this distance. -/
def ComputesHalting (d : Pt → ℝ) :=
  Algorithm (fun q : Name d => q.1) (fun _ => bit Machine.Predicate)

theorem ComputesHalting.not_computable {d : Pt → ℝ} (h : ComputesHalting d) (q : Name d) :
    ¬ Computable q.1 := fun hq =>
  Machine.predicate_not_computable ((bit_computable _).mp (h.ordinary q hq))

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

variable {H : Escape.Formula} {M e : ℕ} (a : Escape.Fixed H M e)

include a in
theorem basin_lower :
    ComputesHalting (fun x => infDist x (Escape.basin H M e)) := by
  refine finish ((answer_alg.many_one (Primrec.id.pair (.const 192000))).map
    (Primrec.nat_lt.comp .id (.const 4)).decide) ?_
  intro q j
  have h := error q j 192000
  norm_num at h
  rw [decide_eq_true_eq]
  exact (a.recover_basin (r := (answer q j 192000 : ℝ)/8000) h).trans (small _)

include a in
theorem complement_lower :
    ComputesHalting (fun x => infDist x (Escape.basin H M e)ᶜ) := by
  refine finish ((answer_alg.many_one (Primrec.id.pair (.const 192000))).map
    (Primrec.nat_lt.comp (.const 4) .id).decide) ?_
  intro q j
  have h := error q j 192000
  norm_num at h
  rw [decide_eq_true_eq]
  exact (a.recover_complement (r := (answer q j 192000 : ℝ)/8000) h).trans (large _)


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

include a in
theorem frontier_lower :
    ComputesHalting (fun x => infDist x (frontier (Escape.basin H M e))) := by
  refine finish (scan_alg.many_one (Primrec.id.pair (.const (192000+1)))) ?_
  intro q j
  rw [scan_spec, a.recover_frontier (fun i => (answer q j i : ℝ)/8000) (fun i _ => error q j i)]
  simp only [Nat.lt_succ_iff,large,id]

end Plane.Distance
