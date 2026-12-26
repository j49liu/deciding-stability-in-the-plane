import Plane.BlowupAnalyticPull
import Plane.BlowupAnalyticDivide

/-!
# The analytic numerator of the lifted field

Multiplication by a coordinate shifts one exponent. Combining the two
shifts with the pullback gives the adjugate, including the orientation
of the second chart.
-/

noncomputable section
namespace Plane.BlowupJet
open Euler.Net AlgebraicSeries Finset Filter Topology
variable {A : Index → Pt} {F : Pt → Pt} {z y : Pt}

private theorem component {g : Index → Pt} (h : HasSum g y) (i : Fin 2) :
    HasSum (fun p => g p i) (y i) := (proj i).hasSum h

private theorem mul_u (h : HasSum (term A z) y) (i : Fin 2) :
    HasSum (fun p : Index => (z 0^p.1*z 1^p.2) *
      (if p.1 = 0 then 0 else A (p.1-1,p.2) i)) (z 0 * y i) := by
  let g (p : Index) : Index := (p.1+1,p.2)
  have hg : Function.Injective g := by
    rintro ⟨u,v⟩ ⟨r,s⟩ he
    simpa [g] using he
  apply (hg.hasSum_iff ?_).mp
  · apply ((component h i).mul_left (z 0)).congr_fun
    intro p
    simp [g,term,pow_succ]
    ring
  · rintro ⟨n,k⟩ hn
    cases n with
    | zero => simp
    | succ n => exact (hn ⟨(n,k),rfl⟩).elim

private theorem mul_v (h : HasSum (term A z) y) (i : Fin 2) :
    HasSum (fun p : Index => (z 0^p.1*z 1^p.2) *
      (if p.2 = 0 then 0 else A (p.1,p.2-1) i)) (z 1 * y i) := by
  let g (p : Index) : Index := (p.1,p.2+1)
  have hg : Function.Injective g := by
    rintro ⟨u,v⟩ ⟨r,s⟩ he
    simpa [g] using he
  apply (hg.hasSum_iff ?_).mp
  · apply ((component h i).mul_left (z 1)).congr_fun
    intro p
    simp [g,term,pow_succ]
    ring
  · rintro ⟨n,k⟩ hk
    cases k with
    | zero => simp
    | succ k => exact (hk ⟨(n,k),rfl⟩).elim

private theorem combine {g : Index → Pt} (h : ∀ i, HasSum (fun p => g p i) (y i)) :
    HasSum g y := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [HasSum,Finset.sum_apply] using! h i

variable (s : Bool) (c : ℝ)

theorem numerator_sum (h : HasSum (term (pull s c A) z) y) :
    HasSum (term (numerator s c A) z) (adj s c z y) := by
  apply combine
  intro i
  fin_cases i
  · apply ((mul_u h (first s)).mul_left (sign s)).congr_fun
    intro p
    by_cases h0 : p.1 = 0 <;> simp [term,numerator,h0]
    ring
  · have hsub := (component h (second s)).sub ((component h (first s)).mul_left c)
    apply ((hsub.sub (mul_v h (first s))).mul_left (sign s)).congr_fun
    intro p
    by_cases h0 : p.2 = 0 <;> simp [term,numerator,h0] <;> ring

theorem numerator_near (h : ∀ᶠ z in 𝓝 (0:Pt), HasSum (term A z) (F z)) :
    ∀ᶠ z in 𝓝 (0:Pt), HasSum (term (numerator s c A) z) (adj s c z (F (chart s c z))) :=
  (pull_near s c h).mono (fun _ hz => numerator_sum s c hz)

theorem lift_near {m : ℕ} (h : ∀ᶠ z in 𝓝 (0:Pt), HasSum (term A z) (F z))
    (hd : Divisible m (numerator s c A)) :
    ∃ G : Pt → Pt,
      (∀ᶠ z in 𝓝 (0:Pt), HasSum (term (divide m (numerator s c A)) z) (G z)) ∧
      (∀ᶠ z in 𝓝 (0:Pt), adj s c z (F (chart s c z)) = (z 0^m) • G z) :=
  divide_near (numerator_near s c h) hd

end Plane.BlowupJet
