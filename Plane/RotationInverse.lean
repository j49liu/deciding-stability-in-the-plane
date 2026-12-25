import Plane.RotationAnalytic

/-! # Reflection realizes the inverse return on the positive ray -/

noncomputable section
namespace Plane.Return.Rotation
open Filter Set Topology Metric Real
open scoped ComplexConjugate

variable {F : ℂ → ℂ} {h : Field F} {x : ℂ} {T : ℝ}

theorem reverse_arc (ht : 0 ≤ T) (hl : (flow h).live x T) :
    LocalFlow.Arc (reflect F) (conj ((flow h).run x T)) T
      (fun s => conj ((flow h).run x (T-s))) := by
  have ha : LocalFlow.Arc F x T ((flow h).run x) := by
    refine ⟨(flow h).start x,?_⟩
    rw [uIcc_of_le ht]
    exact fun t hu => LocalFlow.solves_lip h.lip (Evolution.live_mono hl hu)
  refine ⟨by simp,fun s hs => ?_⟩
  have hd := (ha.reverse ht).solve s hs
  have hu := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hd
  simpa [reflect,Function.comp_def] using hu

theorem reflect_periodic (hp : (flow h).Returns x) :
    (flow h.reflected).Returns (conj x) := by
  obtain ⟨T,ht,hl,he⟩ := hp
  have hr := reverse_arc ht.le hl
  rw [he] at hr
  exact ⟨T,ht,⟨_,hr⟩,by simpa [(flow h).start] using! hr.value h.reflected.lip⟩

variable {r y s U : ℝ}

theorem Hit.time_pos (a : Hit h r y T) : 0 < T := pi_pos.trans_le a.bounds.1

theorem Hit.unique (a : Hit h r y T) (b : Hit h r s U) : y = s := by
  rcases lt_trichotomy T U with ht|ht|ht
  · exact (b.first _ ⟨a.time_pos,ht⟩ _ a.radius a.value).elim
  · rw [← ht] at b
    exact Complex.ofReal_injective (a.value.symm.trans b.value)
  · exact (a.first _ ⟨b.time_pos,ht⟩ _ b.radius b.value).elim

theorem Hit.inverse (a : Hit h r y T) (hr : 0 < r) :
    Hit h.reflected y r T := by
  have ha := reverse_arc a.time_pos.le a.live
  rw [a.value,Complex.conj_ofReal] at ha
  refine ⟨hr,a.bounds,⟨_,ha⟩,?_,fun t ht u hu he => ?_⟩
  · simpa [(flow h).start] using! ha.value h.reflected.lip
  · have heq : (flow h.reflected).run y t = conj ((flow h).run ↑r (T-t)) :=
      ha.at_time h.reflected.lip (mem_uIcc.mpr (.inl (Ioo_subset_Icc_self ht)))
    rw [heq] at he
    apply a.first (T-t) ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩ u hu
    simpa using congrArg (conj : ℂ → ℂ) he

namespace MapData
variable (m : MapData h)

lemma limit : Tendsto m.P (𝓝[>] 0) (𝓝 0) := by
  have hh := m.analytic.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [m.zero] at hh

lemma to_pos : Tendsto m.P (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨m.limit,(near_iff.mp m.near).mono (fun _ ht => ht.radius)⟩

theorem inverse {G : ℂ → ℂ} {k : Field G} (n : MapData k) (he : G = reflect F) : Near fun r => n.P (m.P r) = r := by
  subst G
  apply near_iff.mpr
  filter_upwards [near_iff.mp m.near,m.to_pos.eventually (near_iff.mp n.near),
    self_mem_nhdsWithin] with r hr hs hr0
  exact hs.unique (hr.inverse hr0)

end MapData
end Plane.Return.Rotation
