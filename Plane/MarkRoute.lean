import Plane.MarkFactorTip

/-!
# Paths of real point blow-ups with named centers

A label records the chart, whether the slope is zero, and a real
algebraic name. The latest blow-up is the head of the list.
-/
noncomputable section
namespace Plane.Resolve.Route
open Euler.Net AlgebraicSeries Filter Topology
open BlowupJet (chart)
open Isolates.Level (read)

abbrev Label := Bool × Bool × ℕ
abbrev Steps := List Label

def Good (p : Label) :=
  (p.1 = true → p.2.1 = true) ∧ (p.2.1 = true ↔ read p.2.2 = 0)
def Valid (l : Steps) := ∀ p ∈ l, Good p

def change : Label → Option Bool → Option Bool
  | _,none => some false
  | p,some b => some (p.1 || (b && p.2.1))
def status (l : Steps) (a : Option Bool) := l.foldr change a

def lift (p : Label) (F : GermMap) := F ∘ chart p.1 (read p.2.2)
def raw (l : Steps) (F : GermMap) := l.foldr lift F
def Found (F : GermMap) (a : Option Bool) :=
  ∃ l : Steps, Valid l ∧ status l a = some false ∧ HasTip (raw l F)

theorem Good.rule {p : Label} (h : Good p) : p.1 = true → read p.2.2 = 0 :=
  fun hs => h.2.mp (h.1 hs)

theorem Good.inc {p : Label} (h : Good p) (a : Option Bool) :
    change p a = some (incident a p.1 (read p.2.2)) := by
  cases a with
  | none => rfl
  | some b =>
    have he : p.2.1 = decide (read p.2.2 = 0) := by
      rw [Bool.eq_iff_iff,decide_eq_true_iff]
      exact h.2
    simp [incident,corner,change,he]

theorem Valid.avoids {l : Steps} (h : Valid l) {F : GermMap} {a : Option Bool}
    (ha : Avoids a F) : Avoids (status l a) (raw l F) := by
  induction l with
  | nil => exact ha
  | cons p l ih =>
    have hp := h p List.mem_cons_self
    have ht := ih (fun q he => h q (List.mem_cons_of_mem _ he))
    rw [show status (p::l) a = change p (status l a) from rfl,hp.inc]
    unfold Avoids
    filter_upwards [off_chart (status l a) hp.rule,(chart_tendsto p.1 (read p.2.2)).eventually ht]
      with z hz he
    exact fun ho => he (hz.mpr ho)

theorem Found.detects {F : GermMap} {a : Option Bool} (h : Found F a) : ¬ Avoids a F := by
  obtain ⟨l,hl,he,ht⟩ := h
  intro h
  have hh := hl.avoids h
  rw [he] at hh
  exact ht.detects hh

theorem Found.step {F : GermMap} {a : Option Bool} {s : Bool} {c : ℕ}
    (hc : s = true → read c = 0)
    (h : Found (F ∘ chart s (read c)) (some (incident a s (read c)))) : Found F a := by
  let p : Label := (s,decide (read c = 0),c)
  have hp : Good p := ⟨fun hs => decide_eq_true (hc hs),decide_eq_true_iff⟩
  obtain ⟨l,hl,he,ht⟩ := h
  refine ⟨l ++ [p],?_,?_,?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact hl q hq
    rwa [List.mem_singleton.mp hq]
  · simpa only [status,List.foldr_append,List.foldr_cons,List.foldr_nil,hp.inc] using he
  simpa only [raw,List.foldr_append,List.foldr_cons,List.foldr_nil,lift,p] using ht

end Plane.Resolve.Route
