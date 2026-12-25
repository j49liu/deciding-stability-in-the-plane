import Plane.DistanceUpper
import Plane.DistanceLower

/-! # The fixed field and the three Turing degrees -/
namespace Plane.Distance
open Metric Escape Scalar Rates

def Degree (d : Euler.Net.Pt → ℝ) : Prop :=
  (∃ q : Name d, Algorithm halt (fun _ => q.val)) ∧ ComputesHalting d

theorem degree {d : Euler.Net.Pt → ℝ} (h : Approximates d 2) (k : ComputesHalting d) :
    Degree d := by
  obtain ⟨n,hn,hp⟩ := h
  have he (i p : ℕ) : |((n (Nat.pair i p).unpair):ℝ)/(p+1) - d (Euler.Net.pt i)| ≤
      2/(p+1) := by simpa using hp i p
  exact ⟨⟨⟨fun m => n m.unpair,he⟩,hn.many_one Primrec.unpair⟩,k⟩

theorem fixed_field :
    ∃ H M e, Fixed H M e ∧
      Index.Complete REPred (fun l => ODE.Basin (field M H e) (ray l)) ∧
      Index.Complete REPred (fun l => Reaches (field M H e) (ray l)) ∧
      Degree (fun x => infDist x (basin H M e)) ∧
      Degree (fun x => infDist x (basin H M e)ᶜ) ∧
      Degree (fun x => infDist x (frontier (basin H M e))) := by
  obtain ⟨H,M,e,a⟩ := fixed_exists
  obtain ⟨h₁,h₂,h₃⟩ := all_upper a
  exact ⟨H,M,e,a,(ray_complete a).1,(ray_complete a).2,degree h₁ (basin_lower a),
    degree h₂ (complement_lower a),degree h₃ (frontier_lower a)⟩

end Plane.Distance
