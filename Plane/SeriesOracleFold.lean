import Plane.SeriesOracleBounds
import Plane.Exact

/-! # Rational finite sums and the integer bound for a finite prefix -/
noncomputable section
namespace Plane.Euler.Net.Series
open Finset Plane.Jet Scalar.Numeric

def radius (i : ℕ) := (normQ (unpack i)).1 + 1

theorem radius_pr : Primrec radius :=
  Primrec.succ.comp (Primrec.fst.comp (normQ_pr.comp unpack_pr))

theorem size_bound (i : ℕ) : ‖pt i‖ + 1 ≤ (radius i : ℝ) := by
  rw [← normQ_val,radius,Nat.cast_add,Nat.cast_one]
  apply add_le_add_left
  generalize normQ (unpack i) = q
  unfold Scalar.Numeric.val
  rw [div_le_iff₀ (by positivity)]
  linarith [show 0 ≤ (q.1:ℝ)*q.2.2 by positivity,Nat.cast_nonneg (α := ℝ) q.2.1]

theorem degree_pr : Primrec degree :=
  Primrec.nat_add.comp (Primrec.fst.comp .unpair) (Primrec.snd.comp .unpair)

theorem pow_pr : Primrec₂ (fun x n : ℕ => x^n) :=
  Primrec₂.unpaired.mp (Primrec.nat_iff.mpr Nat.Primrec.pow)

abbrev Args := ℕ × ℕ × List ℕ

def sample (c : List ℕ) (k : ℕ) := pt (c.getD k 0)

def partialValue (p : Args) := ∑ k ∈ range p.2.1, term (sample p.2.2) (pt p.1) k

private theorem coord {α : Type} [Primcodable α] {f : α → ℕ} (h : Primrec f)
    (j : Fin 2) : Exact (fun a => ((pt (f a) j):ℂ)) := by
  fin_cases j
  · exact ⟨_,Primrec.fst.comp (unpack_pr.comp h),fun _ => rfl⟩
  · exact ⟨_,Primrec.snd.comp (unpack_pr.comp h),fun _ => rfl⟩

private theorem index_pr : Primrec (fun z : Args × ℕ => z.1.2.2.getD z.2 0) :=
  (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp .fst)) .snd

private theorem scalar_fold (i : Fin 2) : Exact (fun p : Args => ((partialValue p i):ℂ)) := by
  simp only [partialValue,Finset.sum_apply,Complex.ofReal_sum]
  apply Exact.sum (Primrec.fst.comp .snd)
  have hi : Primrec (fun z : Args × ℕ => z.1.1) := Primrec.fst.comp .fst
  simp only [term,mono,sample,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow]
  exact (((coord hi 0).pow (Primrec.fst.comp (Primrec.unpair.comp .snd))).mul
    ((coord hi 1).pow (Primrec.snd.comp (Primrec.unpair.comp .snd)))).mul (coord index_pr i)

theorem prefix_eval :
    ∃ V : Args → ℕ, Primrec V ∧ ∀ p, pt (V p) = partialValue p := by
  obtain ⟨v,hv,ev⟩ := scalar_fold 0
  obtain ⟨u,hu,eu⟩ := scalar_fold 1
  refine ⟨fun p => Encodable.encode (v p,u p),Primrec.encode.comp (hv.pair hu),?_⟩
  intro p
  funext j
  fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one,pt_zero,pt_one,unpack_encode]
  · exact Complex.ofReal_injective (ev p)
  · exact Complex.ofReal_injective (eu p)

def cap (p : Args) :=
  (∑ k ∈ range p.2.1, p.1 ^ degree k * radius (p.2.2.getD k 0)) + 1

theorem cap_pr : Primrec cap := by
  let a (p : Args) (k : ℕ) := p.1^degree k * radius (p.2.2.getD k 0)
  have ha : Primrec₂ a :=
    (Primrec.nat_mul.comp (pow_pr.comp (Primrec.fst.comp Primrec.fst)
      (degree_pr.comp .snd)) (radius_pr.comp index_pr)).to₂
  let s (p : Args) (n : ℕ) := ∑ k ∈ range n, a p k
  have hs : Primrec₂ s := by
    apply (Primrec.nat_rec (f := fun _ : Args => (0:ℕ)) (.const _)
      (g := fun p z => z.2 + a p z.1)
      ((Primrec.nat_add.comp (Primrec.snd.comp .snd)
        (ha.comp .fst (Primrec.fst.comp .snd))).to₂)).of_eq
    intro p n
    induction n with
    | zero => simp [s]
    | succ n ih =>
      change _ + a p n = ∑ k ∈ range (n+1), a p k
      rw [sum_range_succ,← show _ = ∑ k ∈ range n, a p k from ih]
  exact Primrec.succ.comp (hs.comp .id (Primrec.fst.comp .snd))

/-- The coefficient at k is requested with precision depending on
the degree, the evaluation radius, and the number of terms. -/
def precision (R d N k : ℕ) := (N+1)*d*((R+1)^degree k)

theorem precision_pr {α : Type} [Primcodable α] {r d n k : α → ℕ}
    (hr : Primrec r) (hd : Primrec d) (hn : Primrec n) (hk : Primrec k) :
    Primrec (fun x => precision (r x) (d x) (n x) (k x)) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.succ.comp hn) hd)
    (pow_pr.comp (Primrec.succ.comp hr) (degree_pr.comp hk))

theorem precision_pos {d : ℕ} (hd : 0 < d) (R N k : ℕ) : 0 < precision R d N k := by
  unfold precision
  positivity

end Plane.Euler.Net.Series
