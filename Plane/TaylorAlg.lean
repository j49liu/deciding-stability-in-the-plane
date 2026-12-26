import Plane.TaylorAlgDiff
import Plane.TaylorAlgProduct

/-!
# Addition and multiplication on scalar Taylor programs

An output coefficient of bidegree (i,j) uses only input tables through
total degree i+j. The second component of each output repeats the first.
-/
noncomputable section
namespace Plane.Foliate.TaylorAlg
open Euler Euler.Net Filter Topology Finset
open AlgebraicSeries (Index Coefficients)
open Focal.Exact (algebraicNames Known)
open BlowupJet (machine machine_re compile compile_pr recode table_re table_exists
  read read_eq read_known)
open Isolates (Coeff)
open Resolve (Jet)

def binaryGraph (b : Bool) : Isolates.Graph := fun p i j c =>
  ∃ T U, Isolates.Valid machine p.unpair.1 (i+j) T ∧ Isolates.Valid machine p.unpair.2 (i+j) U ∧
    Says c (binary b (read T) (read U) (i,j))

theorem binary_known {α : Type} [Primcodable α] {T U i j : α → ℕ} (b : Bool)
    (ht : Primrec T) (hu : Primrec U) (hi : Primrec i) (hj : Primrec j) :
    algebraicNames.Known (fun x => binary b (read (T x)) (read (U x)) (i x,j x)) := by
  cases b
  · exact (read_known ht (hi.pair hj) 0).add (read_known hu (hi.pair hj) 0)
  simp only [binary,ite_true]
  apply Known.sum (Primrec.succ.comp hi)
  apply Known.sum (Primrec.succ.comp (hj.comp .fst))
  have hx := Primrec.fst (α := α × ℕ) (β := ℕ)
  have hy := Primrec.fst.comp hx
  have hk := Primrec.snd.comp hx
  have hp := (Primrec.nat_sub.comp (hi.comp hy) hk).pair
    (Primrec.nat_sub.comp (hj.comp hy) .snd)
  exact (read_known (ht.comp hy) (hk.pair .snd) 0).mul (read_known (hu.comp hy) hp 0)

theorem binaryGraph_re (b : Bool) : Isolates.Enumerable (binaryGraph b) := by
  unfold Isolates.Enumerable binaryGraph
  apply enum_exists
  apply enum_exists
  have hx := Primrec.fst (α := (ℕ × ℕ × ℕ × Coeff) × ℕ) (β := ℕ)
  have hy := Primrec.fst.comp hx
  have hp := Primrec.unpair.comp (Primrec.fst.comp hy)
  have hz := Primrec.snd.comp hy
  have hi := Primrec.fst.comp hz
  have hv := Primrec.snd.comp hz
  have hj := Primrec.fst.comp hv
  have hn := Primrec.nat_add.comp hi hj
  have ht := Primrec.snd.comp hx
  exact both (table_re machine_re (Primrec.fst.comp hp) hn ht)
    (both (table_re machine_re (Primrec.snd.comp hp) hn .snd)
      (says_re (Primrec.snd.comp hv) (binary_known b ht .snd hi hj)))

def add (e d : ℕ) := compile (binaryGraph_re false) (Nat.pair e d)
def mul (e d : ℕ) := compile (binaryGraph_re true) (Nat.pair e d)

theorem add_pr : Primrec₂ add :=
  (compile_pr (binaryGraph_re false)).comp (Primrec₂.natPair.comp .fst .snd)

theorem mul_pr : Primrec₂ mul :=
  (compile_pr (binaryGraph_re true)).comp (Primrec₂.natPair.comp .fst .snd)

variable {e d : ℕ} {A B : Jet} {f g : Pt → ℝ}

theorem binary_read (b : Bool) (he : Coefficients machine e A) (hd : Coefficients machine d B)
    {i j T U : ℕ} (ht : Isolates.Valid machine e (i+j) T) (hu : Isolates.Valid machine d (i+j) U) :
    binary b (read T) (read U) (i,j) = binary b A B (i,j) := by
  cases b
  · simp [binary,read_eq he ht (i,j) le_rfl,read_eq hd hu (i,j) le_rfl]
  simp only [binary,ite_true]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro l hl
  rw [mem_range] at hk hl
  rw [read_eq he ht (k,l) (by dsimp; omega),read_eq hd hu (i-k,j-l) (by dsimp; omega)]

theorem binary_coeff (b : Bool) (he : Coefficients machine e A) (hd : Coefficients machine d B) :
    Coefficients machine (compile (binaryGraph_re b) (Nat.pair e d)) (scalar (binary b A B)) := by
  apply (recode (binaryGraph_re b)).mpr
  constructor
  · intro i j
    obtain ⟨T,hT⟩ := table_exists he (i+j)
    obtain ⟨U,hU⟩ := table_exists hd (i+j)
    obtain ⟨c,hc⟩ := says_exists (binary_known b (.const T) (.const U) (.const i) (.const j))
    simp only [binaryGraph,Nat.unpair_pair]
    exact ⟨c,T,U,hT,hU,hc⟩
  intro i j c hc
  simp only [binaryGraph,Nat.unpair_pair] at hc
  obtain ⟨T,U,hT,hU,hv⟩ := hc
  rw [binary_read b he hd hT hU] at hv
  exact hv.vector_eq

theorem Named.add (hf : Named e f) (hg : Named d g) :
    Named (add e d) (fun z => f z + g z) := by
  obtain ⟨A,F,he,hA,hF⟩ := hf
  obtain ⟨B,G,hd,hB,hG⟩ := hg
  apply scalar_named (binary_coeff false he hd)
  filter_upwards [hA,hB,hF,hG] with z ha hb hu hv
  rw [← hu,← hv]
  exact add_sum ha hb

theorem Named.mul (hf : Named e f) (hg : Named d g) :
    Named (mul e d) (fun z => f z * g z) := by
  obtain ⟨A,F,he,hA,hF⟩ := hf
  obtain ⟨B,G,hd,hB,hG⟩ := hg
  apply scalar_named (binary_coeff true he hd)
  filter_upwards [hA,hB,hF,hG] with z ha hb hu hv
  rw [← hu,← hv]
  exact mul_sum ha hb

end Plane.Foliate.TaylorAlg
