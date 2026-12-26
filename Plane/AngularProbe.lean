import Plane.ProbeQuery
import Plane.ProbeExitTests
import Plane.SpiralSection
import Plane.ReturnBounded

/-! # Effective strict signs at arbitrary positive rational radii -/

noncomputable section
namespace Plane.Angular
open Real Set Scalar Numeric Euler Euler.Net Probe
open Probe.Exit (Ratio number known_number)
open Spiral (axis P)
open Escape (coords)

theorem known_turn {α : Type} [Primcodable α] {D : Region α} :
    Known D (fun _ _ => 2*π) := by
  let C (z : α × ℕ) : Box :=
    (rat (Turn.rounded (4*(z.2+1))) (2*(z.2+1)),rat 1 (z.2+1),true)
  have hn : Primrec (fun z : α × ℕ => z.2+1) := Primrec.succ.comp .snd
  have hc : Primrec C :=
    (rat_pr.comp (Turn.rounded_pr.comp (Primrec.nat_mul.comp (.const 4) hn))
      (Primrec.nat_mul.comp (.const 2) hn)).pair
      ((rat_pr.comp (.const 1) hn).pair (.const true))
  refine Known.approx (A := fun (_ : α) (_ : ℕ) _ => (0:ℕ) = 0)
    (Tested.const (Primrec.eq.comp (.const (0:ℕ)) (.const 0)).computablePred.to_re) hc ?_ ?_
  · intro a _ _ n _
    obtain ⟨hl,hu⟩ := Turn.gap (Nat.succ_pos n)
    simp only [Turn.time,← mul_div_assoc,mul_one] at hl hu
    simp only [Box.Contains,C,rat_val,Nat.cast_one,abs_of_nonneg (sub_nonneg.mpr hl)]
    exact sub_le_iff_le_add'.mpr hu
  · intro a _ _ ε he
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
    exact ⟨n,rfl,by simpa [C] using hn⟩

def Sign (f : Evolution Pt) (outer : Bool) (r : ℝ) :=
  0 < r ∧ f.live (axis r) (2*π) ∧ if outer then r < P f r else P f r < r

theorem value {f : Evolution ℂ} {F : ℂ → ℂ}
    (ha : Spiral.Angular (pointField F)) (hf : f.Solves F)
    {r : ℝ} (hr : 0 ≤ r) (hl : f.live r (2*π)) :
    (f.run r (2*π)).re = P (pointFlow f) r := by
  have hl' : (pointFlow f).live (axis r) (2*π) := by rwa [← Spiral.coords_real,pointFlow_live]
  have h := (Spiral.back ha (point_traces hf) hr hl').1
  rw [← Spiral.coords_real,pointFlow_run] at h
  exact congrFun h 0

variable {D : ℕ → Prop} {f : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}

theorem signs (s : System (fun e _ => D e) f F)
    (ha : ∀ e, D e → Spiral.Angular (pointField (F e))) (outer : Bool) :
    ∃ A : ℕ × Ratio → Prop, REPred A ∧ ∀ e, D e → ∀ q,
      (A (e,q) ↔ Sign (pointFlow (f e)) outer (number q)) := by
  let W := UnitDomain (fun a : ℕ × Ratio => D a.1)
  have hs : System W (fun z => f z.1) (fun z => F z.1) :=
    (s.precomp .fst).weaken fun _ _ h => h.1
  have hr : Known W (fun a _ => number a.2) := known_number .snd
  have hz : K W (fun a _ => (number a.2:ℂ)) := ⟨hr,Known.zero⟩
  obtain ⟨hl,hy⟩ := hs.run hz known_turn (fun _ _ _ => two_pi_pos.le)
  have ht : Tested W (fun a _ => Sign (pointFlow (f a.1)) outer (number a.2)) := by
    have hr' := hr.weaken (D' := fun a x => W a x ∧ (f a.1).live (number a.2) (2*π))
      (fun _ _ h => h.1)
    have he : Tested (fun a x => W a x ∧ (f a.1).live (number a.2) (2*π))
        (fun a _ => if outer then number a.2 < ((f a.1).run (number a.2) (2*π)).re
         else ((f a.1).run (number a.2) (2*π)).re < number a.2) := by
      cases outer
      · exact hy.1.lt hr'
      · exact hr'.lt hy.1
    apply (hr.pos.and (hl.guard he)).iff
    intro a x hx
    obtain ⟨o,u,_,h⟩ := s
    have hf := (h a.1 x hx.1).2
    simp only [Sign,← Spiral.coords_real,pointFlow_live]
    apply and_congr_right
    intro hp
    apply and_congr_right
    intro hu
    rw [value (ha a.1 hx.1) hf hp.le hu]
  obtain ⟨A,hA,hA'⟩ := ht.compact
  exact ⟨A,hA,fun e he q => (hA' (e,q) he).trans
    ⟨fun h => h 0 (by simp),fun h _ _ => h⟩⟩

end Plane.Angular
