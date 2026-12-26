import Plane.BlowupJetTable

/-! # Uniform algebraic coefficient graph on both centered charts -/
noncomputable section
namespace Plane.BlowupJet
open Euler Euler.Net AlgebraicSeries Focal.Exact
open Isolates (Table Coeff Graph)

abbrev Request := ℕ × Bool × Bool × ℕ

def code (e : ℕ) (a s : Bool) (c : ℕ) := Encodable.encode (e,a,s,c)
def data (k : ℕ) := (Encodable.decode (α := Request) k).getD (0,false,false,0)

@[simp] theorem data_code (e : ℕ) (a s : Bool) (c : ℕ) : data (code e a s c) = (e,a,s,c) := by
  simp [code,data]

theorem data_pr : Primrec data := Primrec.option_getD.comp .decode (.const _)

theorem code_pr {α : Type} [Primcodable α] {e c : α → ℕ} {a s : α → Bool}
    (he : Primrec e) (ha : Primrec a) (hs : Primrec s) (hc : Primrec c) :
    Primrec (fun x => code (e x) (a x) (s x) (c x)) :=
  Primrec.encode.comp (he.pair (ha.pair (hs.pair hc)))

def output (T k n j : ℕ) :=
  raw (data k).2.1 (data k).2.2.1 (algebraicNames.val (data k).2.2.2) (read T) (n,j)

def transformed (g : Graph) : Graph := fun k n j y =>
  ∃ T, Isolates.Valid g (data k).1 n T ∧ vector y = output T k n j

variable {g : Graph}

theorem output_known {α : Type} [Primcodable α] {t k n j : α → ℕ}
    (ht : Primrec t) (hk : Primrec k) (hn : Primrec n) (hj : Primrec j) (b : Fin 2) :
    algebraicNames.Known (fun x => output (t x) (k x) (n x) (j x) b) := by
  have h := Primrec.snd.comp (data_pr.comp hk)
  exact raw_known (Primrec.fst.comp h) (Primrec.fst.comp (Primrec.snd.comp h))
    (Primrec.snd.comp (Primrec.snd.comp h)) ht hn hj b

theorem output_exists (T k n j : ℕ) : ∃ y : Coeff, vector y = output T k n j := by
  have h (b : Fin 2) : ∃ i, algebraicNames.val i = output T k n j b := by
    obtain ⟨f,_,he⟩ := output_known (α := ℕ) (.const T) (.const k) (.const n) (.const j) b
    exact ⟨f 0,he 0⟩
  obtain ⟨i,hi⟩ := h 0
  obtain ⟨l,hl⟩ := h 1
  refine ⟨(i,l),funext fun b => ?_⟩
  fin_cases b
  · exact hi
  · exact hl

theorem transformed_re (hg : Isolates.Enumerable g) : Isolates.Enumerable (transformed g) := by
  unfold Isolates.Enumerable transformed
  apply enum_exists
  have hz := Primrec.fst (α := ℕ × ℕ × ℕ × Coeff) (β := ℕ)
  have hk := Primrec.fst.comp hz
  have hn := Primrec.fst.comp (Primrec.snd.comp hz)
  have hq := Primrec.snd.comp (Primrec.snd.comp hz)
  have hj := Primrec.fst.comp hq
  have hy := Primrec.snd.comp hq
  have ht := table_re hg (Primrec.fst.comp (data_pr.comp hk)) hn .snd
  have hv (b : Fin 2) := output_known .snd hk hn hj b
  have h₀ := (Known.code _ (Primrec.fst.comp hy)).eq_re (hv 0)
  have h₁ := (Known.code _ (Primrec.snd.comp hy)).eq_re (hv 1)
  refine both ht ((both h₀ h₁).of_eq ?_)
  intro x
  refine ⟨fun ⟨h₀,h₁⟩ => funext fun b => ?_,fun h => ⟨congrFun h 0,congrFun h 1⟩⟩
  fin_cases b
  · exact h₀
  · exact h₁

variable {e : ℕ} {A : Index → Pt}

theorem transformed_coeff (h : Coefficients g e A) (a s : Bool) (c : ℕ) :
    Coefficients (transformed g) (code e a s c) (raw a s (algebraicNames.val c) A) := by
  constructor
  · intro n j
    obtain ⟨T,hT⟩ := table_exists h n
    obtain ⟨y,hy⟩ := output_exists T (code e a s c) n j
    exact ⟨y,T,by simpa using hT,hy⟩
  · rintro n j y ⟨T,hT,hy⟩
    simp only [output,data_code] at hT hy
    exact hy.trans (raw_read h hT a s _ n j le_rfl)

def shifted (g : Graph) : Graph :=
  fun k n j y => g k.unpair.1 (n+k.unpair.2) j y

theorem shifted_re (hg : Isolates.Enumerable g) : Isolates.Enumerable (shifted g) := by
  have h := Primrec.unpair.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ × Coeff))
  have hn := Primrec.nat_add.comp (Primrec.fst.comp .snd) (Primrec.snd.comp h)
  unfold Isolates.Enumerable at hg
  have hh := Euler.pre hg ((Primrec.fst.comp h).pair (hn.pair (Primrec.snd.comp .snd)))
  exact hh

theorem shifted_coeff (h : Coefficients g e A) (m : ℕ) :
    Coefficients (shifted g) (Nat.pair e m) (divide m A) := by
  constructor
  · intro i j; simp only [shifted,Nat.unpair_pair]; exact h.get _ _
  · intro i j y hy; simp only [shifted,Nat.unpair_pair] at hy; exact h.exactCoeff _ j y hy

end Plane.BlowupJet
