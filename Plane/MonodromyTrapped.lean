import Plane.MonodromyDirection
import Plane.MonodromyHit
import Plane.WindingTrap

/-!
# Every trapped orbit hits the slit

A periodic orbit in the disk surrounds the isolated equilibrium. A
regular limit point would yield either such an orbit or a connection
with a limiting direction. The argument uses only the forward arcs
in the closed disk under consideration.
-/

namespace Plane.Monodromy
open Evolution Slit Set Filter Topology

def NoDirection (f : Evolution ℂ) :=
  ∀ x, x ≠ 0 → f.Attracted x → ¬ f.HasDirection x

structure Disk (f b : Evolution ℂ) (F : ℂ → ℂ) (v : ℂ) (R : ℝ) : Prop where
  reverse : f.Reverses b
  solves : f.Solves F
  continuous : Continuous F
  analytic : AnalyticAt ℝ F 0
  isolated : ∀ z, z ≠ 0 → ‖z‖ < R → F z ≠ 0
  unit : ‖v‖ = 1
  regular : Regular F v R
  absent : NoDirection f

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {v x y z : ℂ} {r R : ℝ}
namespace Disk
variable (D : Disk f b F v R)
include D

theorem no_period (hr : r < R) (hx : x ≠ 0) (h : f.Trapped x r)
    (ha : Avoids f v x) : ¬ f.Returns x := by
  intro hp
  have hb (t : ℝ) (ht : 0 ≤ t) := (h t ht).2.trans_lt hr
  obtain ⟨T,hT,he,hn⟩ := Winding.surrounds D.reverse (fun t ht => (h t ht).1)
    D.solves D.continuous D.isolated hx hp hb
  have hc := continuous_run (h T hT.le).1
  have he' := (f.start x).trans he.symm
  have hR := (norm_nonneg _).trans_lt (hb _ hT.le)
  have hout := Winding.outside (z := pt v R) hT.le hc he' (fun t ht =>
    (hb t ht.1).trans_eq (norm_pt D.unit hR.le).symm)
  have hstay (t : ℝ) (ht : t ∈ Icc 0 T) (u : ℝ) (hu : u ∈ Icc 0 R) :
      f.run x t ≠ pt v u := by
    intro hh
    rcases hu.1.eq_or_lt with hu|hu
    · exact D.reverse.nonzero hx ht.1 (h t ht.1).1 (by simpa [pt,← hu] using hh)
    rcases ht.1.eq_or_lt with ht|ht
    · exact ha _ hT ⟨u,hu,he'.symm.trans (ht.symm ▸ hh)⟩
    exact ha _ ht ⟨u,hu,hh⟩
  have hh := Winding.path (δ := pt v) hT.le hR.le hc (by unfold pt;fun_prop) he' hstay hout
  apply hn
  simpa [pt] using hh

theorem hit (hr : r < R) (hx : x ≠ 0) (h : f.Trapped x r) : ¬ Avoids f v x := by
  intro ha
  have no_attract {y : ℂ} (hy : y ≠ 0) (hn : Avoids f v y) : ¬ f.Attracted y :=
    fun ht => D.absent y hy ht (direction D.reverse D.solves D.analytic D.unit hy ht hn)
  have hreg : Regular F v r := fun u hu => D.regular u ⟨hu.1,hu.2.trans hr.le⟩
  obtain ⟨y,hy,hy'⟩ := Transverse.cluster_ne h (no_attract hx ha)
  have hty := Cycle.trap_cluster h hy'
  have hay := avoid_cluster D.solves D.unit hreg h ha hy'
  obtain ⟨z,hz,hz'⟩ := Transverse.cluster_ne hty (no_attract hy hay)
  have htz := Cycle.trap_cluster hty hz'
  have hw := D.reverse.nonzero hz zero_le_one (htz 1 zero_le_one).1
  obtain ⟨C⟩ := Transverse.chart_exists D.continuous
    (D.isolated _ hw ((htz 1 zero_le_one).2.trans_lt hr))
  have hv := Cycle.visits C D.solves hty hz' one_pos C.center
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨u,hu,_,hu',_⟩ := hv 1
  obtain ⟨w,hw,_,hw',_⟩ := hv (u+1)
  have hu0 : 0 < u := by linarith
  have huw : u < w := by linarith
  have hw0 := hu0.trans huw
  have hne : C.X (f.run y u) ≠ C.X (f.run y w) := by
    intro he
    have heq : f.run y u = f.run y w := C.inj (Complex.ext he (hu'.1.trans hw'.1.symm))
    exact D.no_period hr hy hty hay
      (D.reverse.returns_of_twice hu0.le huw (hty w hw0.le).1 heq)
  have hblock := Cycle.blocked C D.solves h D.reverse (D.no_period hr hx h ha) hy'
  rcases hne.lt_or_gt with hlt|hgt
  · exact hblock u w hu0 hw0 hu' hw' hlt
  · exact hblock w u hw0 hu0 hw' hu' hgt

/-- An exit or a transverse intersection persists for nearby starts.
The witnessing time is uniformly bounded in that neighborhood. -/
theorem exit_or_hit (hr : r < R) (hx : x ≠ 0) (hrx : ‖x‖ = r) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ∃ t ∈ Ioc 0 B, f.live y t ∧
      (r < ‖f.run y t‖ ∨ On v (f.run y t)) := by
  by_cases ho : ∃ t, 0 ≤ t ∧ f.live x t ∧ r < ‖f.run x t‖
  · obtain ⟨T,hT,hl,hb⟩ := ho
    rcases hT.eq_or_lt with he|hp
    · rw [← he,f.start,hrx] at hb
      exact (lt_irrefl _ hb).elim
    have ha : ∀ᶠ y in 𝓝 x, f.live y T :=
      (f.domain.preimage (continuous_id.prodMk (continuous_const (y := T)))).eventually_mem hl
    refine ⟨T,?_⟩
    filter_upwards [ha,(continuous_at_time hl).norm.tendsto.eventually (lt_mem_nhds hb)]
      with y hy hy'
    exact ⟨T,⟨hp,le_rfl⟩,hy,.inl hy'⟩
  push Not at ho
  have ht : f.Trapped x r := fun t h =>
    ⟨f.continuation x r ho t h,ho t h (f.continuation x r ho t h)⟩
  have hit' := D.hit hr hx ht
  unfold Avoids at hit'
  push Not at hit'
  obtain ⟨t,hp,u,hu,he⟩ := hit'
  have hbound := (ht t hp.le).2
  rw [he,norm_pt D.unit hu.le] at hbound
  obtain ⟨B,hB⟩ := persist D.solves D.unit hp (ht t hp.le).1 he hu
    (D.regular u ⟨hu,hbound.trans hr.le⟩)
  refine ⟨B,hB.mono ?_⟩
  rintro y ⟨s,hs,hl,hh⟩
  exact ⟨s,hs,hl,.inr hh⟩

end Disk
end Plane.Monodromy
