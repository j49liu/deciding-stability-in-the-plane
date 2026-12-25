import Plane.DistanceFamily

/-! # Halting-oracle computation of the three distance functions -/
namespace Plane.Distance
open Euler.Net Metric Set Scalar Rates

theorem two {f : Pt → ℝ} (h : Approximates f 1) : Approximates f 2 := by
  obtain ⟨k,hk,he⟩ := h
  refine ⟨k,hk,fun i p => (he i p).trans ?_⟩
  gcongr
  norm_num

theorem add {f g : Pt → ℝ} (hf : Approximates f 1) (hg : Approximates g 1) :
    Approximates (fun x => f x + g x) 2 := by
  obtain ⟨m,hm,h₁⟩ := hf
  obtain ⟨n,hn,h₂⟩ := hg
  refine ⟨fun z => m z + n z,(hm.pair hn).map Primrec.nat_add,fun i p => ?_⟩
  have ha := abs_le.mp (h₁ i p)
  have hb := abs_le.mp (h₂ i p)
  push_cast at *
  rw [add_div,show (2:ℝ)/(p+1) = 1/(p+1) + 1/(p+1) by ring,abs_le]
  constructor <;> linarith

theorem extend {S : Set Pt} (h : Approximates (fun x => infDist x S) 2) :
    ∃ n : ℕ × ℕ → ℕ, Algorithm halt (fun _ => n) ∧ ∀ (x : Pt) (i p : ℕ),
      dist x (pt i) ≤ 1/(p+1) → |(n (i,p):ℝ)/(p+1) - infDist x S| ≤ 3/(p+1) := by
  obtain ⟨n,hn,he⟩ := h
  refine ⟨n,hn,fun x i p hi => ?_⟩
  have h' := (lipschitz_infDist_pt S).dist_le_mul x (pt i)
  rw [Real.dist_eq,NNReal.coe_one,one_mul] at h'
  have ha := abs_le.mp (h'.trans hi)
  have hb := abs_le.mp (he i p)
  norm_num at hb
  rw [show (3:ℝ)/(p+1) = 2/(p+1)+1/(p+1) by ring,abs_le]
  constructor <;> linarith

open Escape
theorem all_upper {H : Formula} {M e : ℕ} (a : Fixed H M e) :
    Approximates (fun x => infDist x (basin H M e)) 2 ∧
    Approximates (fun x => infDist x (basin H M e)ᶜ) 2 ∧
    Approximates (fun x => infDist x (frontier (basin H M e))) 2 := by
  obtain ⟨ho,hp,hr⟩ := reach a
  obtain ⟨hs,hc,_⟩ := a.nonempty
  have h₁ := upper (f := fun x => infDist x (basin H M e))
    (fun _ => infDist_nonneg) (open_cut ho hs hp)
  have h₂ := lower (f := fun x => infDist x (basin H M e)ᶜ)
    (fun _ => infDist_nonneg) (hr.of_eq fun _ => closed_iff ho hc _ _)
  exact ⟨two h₁,two h₂,by simp_rw [sum_dist hs hc]; exact add h₁ h₂⟩

end Plane.Distance
