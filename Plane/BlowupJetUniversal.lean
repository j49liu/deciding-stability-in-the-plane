import Plane.BlowupJetTests
import Rates.Universal

/-!
# A uniform compiler for finite sequences of centered charts

A chart step maps a program for the two coefficient sequences to
another program in the same numbering. The compiler does not need
to know the exceptional order when it constructs the new index.
-/
noncomputable section
namespace Plane.BlowupJet
open Euler.Net AlgebraicSeries Focal.Exact
open Isolates (Graph Coeff)

def machine : Graph := fun e i j y =>
  Rates.Universal.U e (Nat.pair i (Nat.pair j (Nat.pair y.1 y.2)))

theorem machine_re : Isolates.Enumerable machine := by
  have hz := Primrec.snd (α := ℕ) (β := ℕ × ℕ × Coeff)
  have hq := Primrec.snd.comp hz
  have hy := Primrec.snd.comp hq
  have hc := Primrec₂.natPair.comp (Primrec.fst.comp hy) (Primrec.snd.comp hy)
  have hp := Primrec₂.natPair.comp (Primrec.fst.comp hz)
    (Primrec₂.natPair.comp (Primrec.fst.comp hq) hc)
  have hr := Euler.pre (P := fun p : ℕ × ℕ => Rates.Universal.U p.1 p.2)
    Rates.Universal.enumerable (Primrec.fst.pair hp)
  exact hr

variable {g : Graph} {A : Index → Pt} {e : ℕ}

theorem compiler (hg : Isolates.Enumerable g) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e, machine (f e) = g e := by
  have hu : Scalar.Enumerable (fun e n =>
      g e n.unpair.1 n.unpair.2.unpair.1 n.unpair.2.unpair.2.unpair) := by
    have hx := Primrec.unpair.comp (Primrec.snd (α := ℕ) (β := ℕ))
    have hy := Primrec.unpair.comp (Primrec.snd.comp hx)
    have hc := Primrec.unpair.comp (Primrec.snd.comp hy)
    have hp := Primrec.fst.pair ((Primrec.fst.comp hx).pair ((Primrec.fst.comp hy).pair hc))
    unfold Isolates.Enumerable at hg
    have hv := Euler.pre hg hp
    exact hv
  obtain ⟨f,hf,he⟩ := Rates.Universal.universal hu
  refine ⟨f,hf,fun e => ?_⟩
  funext i j y
  exact propext (by simpa only [machine,Nat.unpair_pair] using
    (he e (Nat.pair i (Nat.pair j (Nat.pair y.1 y.2)))).symm)

def compile (hg : Isolates.Enumerable g) : ℕ → ℕ := (compiler hg).choose

theorem compile_pr (hg : Isolates.Enumerable g) : Primrec (compile hg) :=
  (compiler hg).choose_spec.1

theorem compile_eq (hg : Isolates.Enumerable g) (e : ℕ) : machine (compile hg e) = g e :=
  (compiler hg).choose_spec.2 e

theorem recode (hg : Isolates.Enumerable g) :
    Coefficients machine (compile hg e) A ↔ Coefficients g e A := by
  constructor
  · intro h
    refine ⟨fun i j => ?_,fun i j y hy => ?_⟩
    · rw [← compile_eq hg e]
      exact h.get i j
    · rw [← compile_eq hg e] at hy
      exact h.exactCoeff _ _ _ hy
  · intro h
    refine ⟨fun i j => ?_,fun i j y hy => ?_⟩
    · rw [compile_eq hg e]
      exact h.get i j
    · rw [compile_eq hg e] at hy
      exact h.exactCoeff _ _ _ hy

abbrev Step := Bool × Bool × ℕ

def request (e : ℕ) (p : Step) := code e p.1 p.2.1 p.2.2

def next (e : ℕ) (p : Step) := compile (primitive_re machine_re) (request e p)

theorem request_pr : Primrec₂ request :=
  code_pr .fst (Primrec.fst.comp .snd) (Primrec.fst.comp (Primrec.snd.comp .snd))
    (Primrec.snd.comp (Primrec.snd.comp .snd))

theorem next_pr : Primrec₂ next := (compile_pr _).comp request_pr

def OrderAt (e : ℕ) (p : Step) (m : ℕ) := Start (transformed machine) (request e p) m

theorem orderAt_re :
    REPred (fun z : ℕ × Step × ℕ => OrderAt z.1 z.2.1 z.2.2) := by
  have hr := request_pr.comp (Primrec.fst (α := ℕ) (β := Step × ℕ)) (Primrec.fst.comp .snd)
  have hs := Euler.pre (start_re (transformed_re machine_re)) (hr.pair (Primrec.snd.comp .snd))
  exact hs

def stepRaw (p : Step) (A : Index → Pt) := raw p.1 p.2.1 (algebraicNames.val p.2.2) A

theorem orderAt_iff (h : Coefficients machine e A) (p : Step) (m : ℕ) :
    OrderAt e p m ↔ Leading m (stepRaw p A) := order_iff h _ _ _

theorem next_coeff (h : Coefficients machine e A) {p : Step} {m : ℕ}
    (hl : Leading m (stepRaw p A)) :
    Coefficients machine (next e p) (divide m (stepRaw p A)) :=
  (recode (primitive_re machine_re)).mpr (primitive_coeff h hl)

/-- The most recently applied chart occupies the head of the list. -/
def run (e : ℕ) (l : List Step) := l.foldr (fun p i => next i p) e

theorem run_pr : Primrec₂ run := by
  change Primrec (fun x : ℕ × List Step => run x.1 x.2)
  exact Primrec.list_foldr (h := fun _ p => next p.2 p.1) .snd .fst
    (next_pr.comp (Primrec.snd.comp .snd) (Primrec.fst.comp .snd))

@[simp] theorem run_nil (e : ℕ) : run e [] = e := rfl
@[simp] theorem run_cons (e : ℕ) (p : Step) (l : List Step) :
    run e (p::l) = next (run e l) p := rfl

end Plane.BlowupJet
