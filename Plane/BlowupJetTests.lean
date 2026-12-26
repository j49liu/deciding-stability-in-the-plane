import Plane.BlowupJetGraph

/-!
# Searching for the first nonzero exceptional row

The test checks each smaller row through its degree bound. A single
nonzero entry witnesses the first surviving row. The search works on
every nonzero input, even if its common exceptional factor is large.
-/
noncomputable section
namespace Plane.BlowupJet
open Euler Euler.Net AlgebraicSeries Focal.Exact
open Isolates (Graph Coeff)

variable {g : Graph} {A : Index → Pt} {e m : ℕ}

def Zero (y : Coeff) := vector y = 0
def Nonzero (y : Coeff) := vector y ≠ 0

theorem zero_re : REPred Zero := by
  have hl := (Known.code algebraicNames (Primrec.fst (α := ℕ) (β := ℕ))).eq_re (Known.zero _)
  have hr := (Known.code algebraicNames (Primrec.snd (α := ℕ) (β := ℕ))).eq_re (Known.zero _)
  apply (both hl hr).of_eq
  intro y
  refine ⟨fun ⟨hl,hr⟩ => funext fun i => ?_,fun h => ⟨congrFun h 0,congrFun h 1⟩⟩
  fin_cases i
  · exact hl
  · exact hr

theorem nonzero_re : REPred Nonzero := by
  have hl := Known.code algebraicNames (Primrec.fst (α := ℕ) (β := ℕ))
  have hr := Known.code algebraicNames (Primrec.snd (α := ℕ) (β := ℕ))
  have h₁ := either (hl.lt_re (Known.zero _)) ((Known.zero _).lt_re hl)
  have h₂ := either (hr.lt_re (Known.zero _)) ((Known.zero _).lt_re hr)
  apply (either h₁ h₂).of_eq
  intro y
  rw [← ne_iff_lt_or_gt,← ne_iff_lt_or_gt]
  refine ⟨fun h hz => h.elim (fun he => he (congrFun hz 0)) (fun he => he (congrFun hz 1)),?_⟩
  intro h
  by_contra! hz
  apply h
  funext i
  fin_cases i
  · exact hz.1
  · exact hz.2

def query (g : Graph) (P : Coeff → Prop) (e i j : ℕ) :=
  ∃ y, g e i j y ∧ P y

theorem query_re {P : Coeff → Prop} (hg : Isolates.Enumerable g) (hp : REPred P)
    {α : Type} [Primcodable α] {e i j : α → ℕ} (he : Primrec e) (hi : Primrec i)
    (hj : Primrec j) : REPred (fun x => query g P (e x) (i x) (j x)) := by
  unfold query
  apply enum_exists
  unfold Isolates.Enumerable at hg
  have h := Euler.pre hg ((he.comp .fst).pair ((hi.comp .fst).pair ((hj.comp .fst).pair .snd)))
  exact both h (Euler.pre hp .snd)

theorem query_zero (h : Coefficients g e A) (i j : ℕ) :
    query g Zero e i j ↔ A (i,j) = 0 := by
  constructor
  · rintro ⟨y,hy,hy'⟩
    exact (h.exactCoeff _ _ _ hy).symm.trans hy'
  · intro hx
    obtain ⟨y,hy⟩ := h.get i j
    exact ⟨y,hy,(h.exactCoeff _ _ _ hy).trans hx⟩

theorem query_nonzero (h : Coefficients g e A) (i j : ℕ) :
    query g Nonzero e i j ↔ A (i,j) ≠ 0 := by
  constructor
  · rintro ⟨y,hy,hy'⟩ hx
    exact hy' ((h.exactCoeff _ _ _ hy).trans hx)
  · intro hx
    obtain ⟨y,hy⟩ := h.get i j
    exact ⟨y,hy,fun hz => hx ((h.exactCoeff _ _ _ hy).symm.trans hz)⟩

def Before (g : Graph) (e m : ℕ) := ∀ i < m, ∀ j < i+2, query g Zero e i j

def Start (g : Graph) (e m : ℕ) := Before g e m ∧ ∃ j, query g Nonzero e m j

theorem before_iff (h : Coefficients g e A) (hl : ∀ i j, i+1 < j → A (i,j) = 0) :
    Before g e m ↔ Divisible m A := by
  simp only [Before,query_zero h]
  refine ⟨fun hb i j hi => ?_,fun hd i hi j _ => hd i j hi⟩
  by_cases hj : j < i+2
  · exact hb i hi j hj
  · exact hl i j (by omega)

theorem start_iff (h : Coefficients g e A) (hl : ∀ i j, i+1 < j → A (i,j) = 0) :
    Start g e m ↔ Leading m A := by
  simp only [Start,before_iff h hl,query_nonzero h,Leading]

theorem start_re (hg : Isolates.Enumerable g) :
    REPred (fun p : ℕ × ℕ => Start g p.1 p.2) := by
  unfold Start Before
  apply both
  · apply enum_all .snd
    apply enum_all (Primrec.nat_add.comp .snd (.const 2))
    exact query_re hg zero_re (Primrec.fst.comp (Primrec.fst.comp .fst))
      (Primrec.snd.comp .fst) .snd
  · apply enum_exists
    exact query_re hg nonzero_re (Primrec.fst.comp .fst) (Primrec.snd.comp .fst) .snd

/-- Graph for the divided transform, with the division order found from the data. -/
def primitive (g : Graph) : Graph := fun e n j y =>
  ∃ m, Start (transformed g) e m ∧ transformed g e (n+m) j y

theorem primitive_re (hg : Isolates.Enumerable g) : Isolates.Enumerable (primitive g) := by
  unfold Isolates.Enumerable primitive
  apply enum_exists
  have ht := transformed_re hg
  have hs := start_re ht
  unfold Isolates.Enumerable at ht
  have hx := Primrec.fst (α := ℕ × ℕ × ℕ × Coeff) (β := ℕ)
  have he := Primrec.fst.comp hx
  have hp := Primrec.snd.comp hx
  have hh := Euler.pre hs (he.pair .snd)
  have hn := Primrec.nat_add.comp (Primrec.fst.comp hp) .snd
  have hu := Euler.pre ht (he.pair (hn.pair (Primrec.snd.comp hp)))
  exact both hh hu

theorem order_iff (h : Coefficients g e A) (a s : Bool) (c : ℕ) :
    Start (transformed g) (code e a s c) m ↔ Leading m (raw a s (algebraicNames.val c) A) :=
  start_iff (transformed_coeff h a s c) (fun _ _ => raw_degree)

theorem primitive_coeff (h : Coefficients g e A) {a s : Bool} {c : ℕ}
    (hl : Leading m (raw a s (algebraicNames.val c) A)) :
    Coefficients (primitive g) (code e a s c) (divide m (raw a s (algebraicNames.val c) A)) := by
  have ht := transformed_coeff h a s c
  constructor
  · intro i j
    obtain ⟨y,hy⟩ := ht.get (i+m) j
    exact ⟨y,m,(order_iff h a s c).mpr hl,hy⟩
  · rintro i j y ⟨n,hn,hy⟩
    obtain rfl := hl.unique ((order_iff h a s c).mp hn)
    exact ht.exactCoeff _ _ _ hy

theorem primitive_total (h : Coefficients g e A) (hne : A ≠ 0) (a s : Bool) (c : ℕ) :
    ∃ m, Start (transformed g) (code e a s c) m ∧
      Coefficients (primitive g) (code e a s c) (divide m (raw a s (algebraicNames.val c) A)) ∧
      (∃ j, divide m (raw a s (algebraicNames.val c) A) (0,j) ≠ 0) := by
  obtain ⟨m,hm⟩ := leading_exists (raw_ne_zero (a := a) (s := s)
    (c := algebraicNames.val c) hne)
  exact ⟨m,(order_iff h a s c).mpr hm,primitive_coeff h hm,hm.divide⟩

end Plane.BlowupJet
