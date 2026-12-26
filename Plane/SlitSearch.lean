import Plane.SlitComplete
import Plane.AngularDecision
import Plane.ProbeDetection

/-! # Compact tests for a first return from a computable point -/
noncomputable section
namespace Plane.Slit
open Set Euler Euler.Net Scalar Numeric Probe
open scoped ComplexConjugate

def compareAt (b : Bool) (r y : ℝ) := if b then r < y else y < r

variable {α : Type} [Primcodable α] {d : Region α}
    {f : α → Evolution ℂ} {F : α → ℂ → ℂ}
    {v : α → ℂ} {r : α → ℝ} {a : α → Pt → ℝ}

def Each (f : Evolution ℂ) (F : ℂ → ℂ) (v : ℂ) (r t : ℝ) (k : Fin 5) (b : Bool) :=
  f.live (pt v r) t ∧
  let z := f.run (pt v r) t
  match k with
  | 0 => 0 < Cycle.speed F v z
  | 1 => side v z ≠ 0 ∨ proj v z < 0
  | 2 => 0 < proj v z ∧ compareAt b r (proj v z)
  | 3 => side v z < 0
  | 4 => 0 < side v z

theorem each_test (s : System d f F)
    (hv : K d (fun i _ => v i)) (hr : Known d (fun i _ => r i))
    (ha : Known d a) (ht : ∀ i x, d i x → 0 ≤ a i x) (b : Bool) (k : Fin 5) :
    Tested d (fun i x => Each (f i) (F i) (v i) (r i) (a i x) k b) := by
  obtain ⟨hl,hz⟩ := s.run (hr.complex.mul hv) ha ht
  let d' := fun i x => d i x ∧ (f i).live (pt (v i) (r i)) (a i x)
  have hv' := (hv.weaken (D' := d') (fun _ _ h => h.1)).conj
  have hr' := hr.weaken (D' := d') (fun _ _ h => h.1)
  have hh := hz.mul hv'
  have hf := (s.weaken (D' := d') (fun _ _ h => h.1)).value hz
  refine hl.guard ?_
  fin_cases k
  · exact (hf.mul hv').2.pos
  · exact (hh.2.ne Known.zero).or (hh.1.lt Known.zero)
  · cases b
    · exact hh.1.pos.and (hh.1.lt hr')
    exact hh.1.pos.and (hr'.lt hh.1)
  · exact hh.2.lt Known.zero
  · exact hh.2.pos

abbrev Triple := QCode × QCode × QCode
def early (q : Triple) := val q.1
def left (q : Triple) := val q.2.1
def right (q : Triple) := val q.2.2
def Guard (q : Triple) := 0 < early q ∧ early q < left q ∧ left q < right q

theorem guard_pr : PrimrecPred Guard := by
  have h₁ : Primrec (fun c : Triple => c.2.1) := Primrec.fst.comp .snd
  have h₂ : Primrec (fun c : Triple => c.2.2) := Primrec.snd.comp .snd
  exact ((ltQ_pr.comp (.const (natQ 0)) .fst).and
    ((ltQ_pr.comp .fst h₁).and (ltQ_pr.comp h₁ h₂))).of_eq
      fun _ => by simp [ltQ_iff,Guard,early,left,right]

def Body (f : Evolution ℂ) (F : ℂ → ℂ) (v : ℂ) (r : ℝ) (q : Triple) (b : Bool) (x : Pt) :=
  let H := Each f F v r
  H (Angular.sample 0 (early q) x) 0 b ∧
  H (Angular.sample (early q) (left q) x) 1 b ∧
  H (Angular.sample (left q) (right q) x) 2 b ∧
  H (left q) 3 b ∧ H (right q) 4 b

theorem known_sample {u w : α → ℝ} (hu : Known d (fun i _ => u i))
    (hw : Known d (fun i _ => w i)) :
    Known d (fun i x => Angular.sample (u i) (w i) x) :=
  hu.add ((hw.sub hu).mul (Window.unit_known 0))

theorem body_test {q : α → Triple} (s : System d f F)
    (hv : K d (fun i _ => v i)) (hr : Known d (fun i _ => r i))
    (hq : Primrec q) (hd : ∀ i x, d i x → Guard (q i) ∧ ‖x‖ ≤ 1) (b : Bool) :
    Tested d (fun i x => Body (f i) (F i) (v i) (r i) (q i) b x) := by
  have h₀ : Known d (fun i _ => early (q i)) := Known.const (Primrec.fst.comp hq)
  have h₁ : Known d (fun i _ => left (q i)) := Known.const (Primrec.fst.comp (Primrec.snd.comp hq))
  have h₂ : Known d (fun i _ => right (q i)) := Known.const (Primrec.snd.comp (Primrec.snd.comp hq))
  have hp i x (h : d i x) := (hd i x h).1.1
  have hm i x (h : d i x) := (hd i x h).1.2.1
  have hu i x (h : d i x) := (hd i x h).1.2.2
  exact (each_test s hv hr (known_sample Known.zero h₀)
    (fun i x h => (Angular.interval_sample (hp i x h) (hd i x h).2).1) b 0).and
    ((each_test s hv hr (known_sample h₀ h₁)
      (fun i x h => (hp i x h).le.trans (Angular.interval_sample (hm i x h) (hd i x h).2).1) b 1).and
    ((each_test s hv hr (known_sample h₁ h₂)
      (fun i x h => ((hp i x h).trans (hm i x h)).le.trans
        (Angular.interval_sample (hu i x h) (hd i x h).2).1) b 2).and
    ((each_test s hv hr h₁ (fun i x h => ((hp i x h).trans (hm i x h)).le) b 3).and
     (each_test s hv hr h₂
      (fun i x h => (((hp i x h).trans (hm i x h)).trans (hu i x h)).le) b 4))))

end Plane.Slit
