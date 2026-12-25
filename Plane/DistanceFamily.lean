import Plane.DistanceGeometry
import Plane.NetSine
import Plane.Translate
import Plane.ScoreDistance

/-! # Pointwise and uniform reachability for the entire escape field -/
namespace Plane.Distance
open Euler.Net Metric Set Scalar Filter Topology

theorem basin_open {F : Pt → Pt} (hf : LocallyLipschitz F) (hz : F 0 = 0) (hs : ODE.LAS F) :
    IsOpen {x | ODE.Basin F x} := by
  obtain ⟨f,_,ho⟩ := Euler.model hf hz
  obtain ⟨δ,hδ,hb⟩ := hs.2
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  have h := (ho.basin x).mpr hx
  obtain ⟨T,hT,hT'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (h.2.eventually (ball_mem_nhds (0:Pt) hδ))).exists
  let U := {y | f.live y T ∧ ‖f.run y T‖ < δ}
  have hu : IsOpen U := (f.continuous.isOpen_inter_preimage f.domain
    (isOpen_lt continuous_norm continuous_const)).preimage
      (continuous_id.prodMk (continuous_const (y := T)))
  refine ⟨U,?_,hu,h.1 T hT,mem_ball_zero_iff.mp hT'⟩
  intro y hy
  exact (ho.basin y).mp (f.attracted_of_entry hT hy.1 ((ho.basin _).mpr (hb _ hy.2)))

open Escape
variable {H : Formula} {M e : ℕ} (a : Fixed H M e)
include a

theorem reach :
    IsOpen (basin H M e) ∧ REPred (fun i => pt i ∈ basin H M e) ∧
      REPred (fun z : Test => closedBall (pt z.1) ((z.2.1:ℝ)/(z.2.2+1)) ⊆ basin H M e) := by
  obtain ⟨o,ho⟩ := sine_oracle (F := field M H) a.formula
  have hf := locallyLipschitz a.score M e
  have hz := (a.unique_zero e 0).mpr rfl
  have ht (z : Euler.Net.Pt) (hz : ‖z‖ < 1/4) : ODE.Basin (field M H e) z := by
    apply a.strip
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm z 0).trans (by linarith)
  have hs : ODE.LAS (field M H e) := ⟨a.stable e,1/4,by norm_num,ht⟩
  exact ⟨basin_open hf hz hs,point_re (ho e) hf hz hs ht, compact_re (ho e) hf hz hs ht⟩

open Scalar.Numeric

theorem ray_complete :
    Index.Complete REPred (fun l => ODE.Basin (field M H e) (ray l)) ∧
      Index.Complete REPred (fun l => Reaches (field M H e) (ray l)) := by
  let r (l : ℕ) := Encodable.encode (natQ 24,natQ l)
  have hr : Primrec r := Primrec.encode.comp ((Primrec.const (natQ 24)).pair natQ_pr)
  have he (l : ℕ) : pt (r l) = ray l := by
    unfold r pt
    rw [unpack_encode]
    simp [ray]
  have hb : REPred (fun l => ODE.Basin (field M H e) (ray l)) :=
    (Euler.pre (reach a).2.1 hr).of_eq (fun l => by rw [he]; rfl)
  have hc := a.ray_hard
  exact ⟨⟨hb,fun _ hp => (Machine.predicate_re_complete.2 hp).trans hc.1⟩,
    ⟨hb.of_eq fun l => (a.reaches_iff _).symm,
      fun _ hp => (Machine.predicate_re_complete.2 hp).trans hc.2⟩⟩

end Plane.Distance
