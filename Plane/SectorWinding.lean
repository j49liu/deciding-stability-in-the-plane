import Plane.SectorCompact
import Plane.SectorDirection

/-!
# Accessible connections in a complementary sector

The complement of the closed sector contains a continuous slit from
zero to the outer circle. Its direction can vary with radius. This
excludes a cycle in the trapped set by the winding number argument.
-/

noncomputable section
namespace Plane.Sector
open Monodromy Evolution Slit Set Filter Topology

structure Side (b : Evolution ℂ) (S : Set ℂ) (R : ℝ) where
  d : Evolution ℂ
  B : ℂ → ℂ
  reverse : b.Reverses d
  complete : b.ForwardComplete
  solves : b.Solves B
  lip : LocallyLipschitz B
  analytic : AnalyticAt ℝ B 0
  isolated : ∀ z, z ≠ 0 → ‖z‖ < R → B z ≠ 0
  v : ℝ → ℂ
  curve : ContinuousOn v (Ici 0)
  unit : ∀ r, 0 ≤ r → ‖v r‖ = 1
  excluded : ∀ z ∈ closure S, z ≠ 0 → ‖z‖ < R → ¬ On (v ‖z‖) z

variable {b : Evolution ℂ} {S : Set ℂ} {x : ℂ} {r R : ℝ}
namespace Side
variable (D : Side b S R)
include D

theorem no_period (hr : r < R) (hx : x ≠ 0) (h : b.Trapped x r)
    (ha : Accessible b S x) : ¬ b.Returns x := by
  intro hp
  have hb (t : ℝ) (ht : 0 ≤ t) := (h t ht).2.trans_lt hr
  obtain ⟨T,hT,he,hn⟩ := Winding.surrounds D.reverse (fun t ht => (h t ht).1)
    D.solves D.lip.continuous D.isolated hx hp hb
  have hc := continuous_run (h T hT.le).1
  have he' := (b.start x).trans he.symm
  have hR := (norm_nonneg _).trans_lt (hb _ hT.le)
  let path := fun u => pt (D.v u) u
  have hd : ContinuousOn path (Icc 0 R) :=
    (Complex.continuous_ofReal.continuousOn.mul (D.curve.mono Icc_subset_Ici_self))
  have hout := Winding.outside (z := path R) hT.le hc he' (fun t ht =>
    (hb t ht.1).trans_eq (norm_pt (D.unit R hR.le) hR.le).symm)
  have hstay (t : ℝ) (ht : t ∈ Icc 0 T) (u : ℝ) (hu : u ∈ Icc 0 R) :
      b.run x t ≠ path u := by
    intro hh
    have hz := D.reverse.nonzero hx ht.1 (h t ht.1).1
    have heq : ‖b.run x t‖ = u := (congrArg norm hh).trans (norm_pt (D.unit _ hu.1) hu.1)
    apply D.excluded _ (ha.stays D.complete ht.1) hz (hb _ ht.1)
    rw [heq]
    exact ⟨u, (norm_pos_iff.mpr hz).trans_eq heq, hh⟩
  have hh := Winding.path (δ := path) hT.le hR.le hc hd he' hstay hout
  apply hn
  simpa [path,pt] using hh

theorem connection (hr : r < R) (hx : x ≠ 0) (h : b.Trapped x r)
    (ha : Accessible b S x) :
    ∃ y, y ≠ 0 ∧ b.Trapped y r ∧ Accessible b S y ∧ b.Attracted y := by
  by_contra! hne'
  obtain ⟨y,hy,hy'⟩ := Transverse.cluster_ne h (hne' x hx h ha)
  have hty := Cycle.trap_cluster h hy'
  have hay := ha.cluster D.complete hy'
  obtain ⟨z,hz,hz'⟩ := Transverse.cluster_ne hty (hne' y hy hty hay)
  have htz := Cycle.trap_cluster hty hz'
  have hw := D.reverse.nonzero hz zero_le_one (htz 1 zero_le_one).1
  obtain ⟨C⟩ := Transverse.chart_exists D.lip.continuous
    (D.isolated _ hw ((htz 1 zero_le_one).2.trans_lt hr))
  have hv := Cycle.visits C D.solves hty hz' one_pos C.center
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨u,hu,_,hu',_⟩ := hv 1
  obtain ⟨w,hw,_,hw',_⟩ := hv (u+1)
  have hu0 : 0 < u := by linarith
  have huw : u < w := by linarith
  have hw0 := hu0.trans huw
  have hne : C.X (b.run y u) ≠ C.X (b.run y w) := by
    intro he
    have heq : b.run y u = b.run y w := C.inj (Complex.ext he (hu'.1.trans hw'.1.symm))
    exact D.no_period hr hy hty hay
      (D.reverse.returns_of_twice hu0.le huw (hty w hw0.le).1 heq)
  have hblock := Cycle.blocked C D.solves h D.reverse (D.no_period hr hx h ha) hy'
  rcases hne.lt_or_gt with hlt|hgt
  · exact hblock u w hu0 hw0 hu' hw' hlt
  · exact hblock w u hw0 hu0 hw' hu' hgt

theorem tail (hr : 0 < r) (hR : r < R) (h : Reaches b S r) : Tail b S := by
  obtain ⟨x,hx,ht,ha⟩ := h.trapped hr D.complete D.reverse.symm
  obtain ⟨y,hy,hu,hb,hc⟩ := D.connection hR hx ht ha
  refine ⟨y,hy,hb,hc,direction D.reverse D.solves D.analytic hy hc D.curve D.unit ?_⟩
  exact fun t ht => D.excluded _ (hb.stays D.complete ht.le)
    (D.reverse.nonzero hy ht.le (hu t ht.le).1) ((hu t ht.le).2.trans_lt hR)

end Side
end Plane.Sector
