import Plane.SeriesOracle

/-!
# Exact rational coefficient programs with total-degree cutoffs

The two input programs take the field index and, respectively, a
multi-index or a radius and a precision. The promise is an absolute
tail estimate for all finite subsets of the total-degree tail. This
form of the estimate permits any enumeration of the monomials.
-/

noncomputable section
namespace Plane.Euler.Net.Series
open Scalar Rates Finset

structure Taylor where
  coeff : ℕ → ℕ → ℕ → ℕ → Prop
  cutoff : ℕ → ℕ → ℕ → ℕ → Prop
  coeff_re : REPred (fun z : ℕ × ℕ × ℕ × ℕ => coeff z.1 z.2.1 z.2.2.1 z.2.2.2)
  cutoff_re : REPred (fun z : ℕ × ℕ × ℕ × ℕ => cutoff z.1 z.2.1 z.2.2.1 z.2.2.2)

def AbsoluteTail (A : ℕ × ℕ → Pt) (R d N : ℕ) :=
  ∀ s : Finset (ℕ × ℕ), (∀ k ∈ s, N ≤ k.1+k.2) →
    ∑ k ∈ s, (R:ℝ)^(k.1+k.2) * ‖A k‖ ≤ (1:ℝ)/2^d

structure ExactName (p : Taylor) (e : ℕ) (A : ℕ × ℕ → Pt) (F : Pt → Pt) : Prop where
  represents : ∀ x : Pt, HasSum (fun k : ℕ × ℕ => (x 0^k.1 * x 1^k.2) • A k) (F x)
  get : ∀ i j, ∃ u, p.coeff e i j u
  exactCoeff : ∀ i j u, p.coeff e i j u → pt u = A (i,j)
  stop : ∀ R d, 0 < d → ∃ N, p.cutoff e R d N
  tail : ∀ R d, 0 < d → ∀ N, p.cutoff e R d N → AbsoluteTail A R d N

variable (p : Taylor)

def compile : Program where
  coeff e k _ u := p.coeff e k.unpair.1 k.unpair.2 u
  cutoff e R d n := ∃ N, p.cutoff e R d N ∧ (N+1)^2 = n
  coeff_re := by
    have hu : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => z.2.1.unpair) :=
      Primrec.unpair.comp (Primrec.fst.comp .snd)
    have h := Primrec.fst.pair ((Primrec.fst.comp hu).pair
      ((Primrec.snd.comp hu).pair (Primrec.snd.comp (Primrec.snd.comp .snd))))
    have h' := pre (P := fun z : ℕ × ℕ × ℕ × ℕ => p.coeff z.1 z.2.1 z.2.2.1 z.2.2.2) p.coeff_re h
    exact h'
  cutoff_re := by
    apply enum_exists
    have hr : Primrec (fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ => z.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp .fst)
    have hd : Primrec (fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ => z.1.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
    have h := pre (P := fun z : ℕ × ℕ × ℕ × ℕ => p.cutoff z.1 z.2.1 z.2.2.1 z.2.2.2)
      p.cutoff_re ((Primrec.fst.comp .fst).pair (hr.pair (hd.pair .snd)))
    have hN : Primrec (fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ => z.1.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
    have h' := (Primrec.eq.comp (pow_pr.comp (Primrec.succ.comp .snd) (.const 2))
      hN).computablePred.to_re
    exact both h h'

variable {p} {e R d N : ℕ} {A : ℕ × ℕ → Pt} {F : Pt → Pt}

theorem AbsoluteTail.paired (h : AbsoluteTail A R d N) (hd : 0 < d) :
    Tail (A ∘ Nat.unpair) R d ((N+1)^2) := by
  apply tail_of_degree
  intro s hs
  have ht : ∀ k ∈ s.image Nat.unpair, N ≤ k.1+k.2 := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact hs i hi
  have hb := h _ ht
  have hu : Function.Injective Nat.unpair := Nat.pairEquiv.symm.injective
  rw [sum_image hu.injOn] at hb
  exact hb.trans (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le))

theorem ExactName.compile (h : ExactName p e A F) :
    Names (Series.compile p) e (A ∘ Nat.unpair) F := by
  constructor
  · intro x
    have hs := Nat.pairEquiv.symm.hasSum_iff.mpr (h.represents x)
    exact hs
  · intro k d _
    exact h.get _ _
  · intro k d _ j hj
    rw [Function.comp_apply,h.exactCoeff _ _ _ hj,sub_self,norm_zero]
    positivity
  · intro R d hd
    obtain ⟨N,hn⟩ := h.stop R d hd
    exact ⟨_,N,hn,rfl⟩
  · rintro R d hd _ ⟨N,hn,rfl⟩
    exact (h.tail R d hd N hn).paired hd

/-- No derivative oracle and no global existence promise are needed. -/
theorem gas_upper {D : ℕ → Prop} {X : ℕ → Pt → Pt}
    (h : ∀ i, D i → ∃ A, ExactName p i A (X i)) (hz : ∀ i, D i → X i 0 = 0) :
    Upper PiTwo D (fun i => ODE.GAS (X i)) := by
  refine (Series.upper (p := compile p) (X := X) ?_ hz).2.2
  intro i hi
  obtain ⟨A,ha⟩ := h i hi
  exact ⟨_,ha.compile⟩

end Plane.Euler.Net.Series
