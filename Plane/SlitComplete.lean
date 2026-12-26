import Plane.SlitBracket

/-! # Departure, slit avoidance, and projection onto an open ray interval -/
noncomputable section
namespace Plane.Slit
open Filter Set Topology Evolution Return

variable {f : Evolution ℂ} {F : ℂ → ℂ} {v : ℂ} {T r y : ℝ} {G : ℝ → Prop}

theorem complete (D : Data f F v r T y) (hc : Continuous F) (hd : f.Solves F)
    (hg : ∀ᶠ s in 𝓝 y, G s) : ∃ l m u : ℚ, Cert f F v r G l m u := by
  obtain ⟨m,u,hm,_,hb⟩ := arrival D hd hg
  have h := hb.self_of_nhds
  let z := pt v r
  have hs : 0 < Cycle.speed F v (f.run z 0) := by rw [f.start]; exact D.depart
  have hp : ContinuousAt (fun t => Cycle.speed F v (f.run z t)) 0 :=
    ((Cycle.cont_speed hc).continuousAt (Cycle.open_domain.mem_nhds
      (show ((z,v),0) ∈ Cycle.domain f from f.initial z))).comp
        (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨a,b,ht,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hp.tendsto.eventually (lt_mem_nhds hs))
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (lt_min ht.2 h.2.1)
  obtain ⟨hlb,hlm⟩ := lt_min_iff.mp hl'
  refine ⟨l,m,u,hl,hlm,h,fun t ht' => ?_,fun t ht' => ?_⟩
  · exact ⟨live_mono D.live ⟨ht'.1,ht'.2.trans (hlm.trans hm).le⟩,
      hsub (show t ∈ Ioo a b from ⟨ht.1.trans_le ht'.1,ht'.2.trans_lt hlb⟩)⟩
  have ht₁ := hl.trans_le ht'.1
  have ht₂ := ht'.2.trans_lt hm
  have hlive := live_mono D.live ⟨ht₁.le,ht₂.le⟩
  refine ⟨hlive,or_iff_not_imp_left.mpr ?_⟩
  intro hh
  have he := recover D.unit (not_not.mp hh)
  rcases lt_trichotomy (proj v (f.run z t)) 0 with hn|hn|hn
  · exact hn
  · have he₀ : f.run z t = 0 := by
      change proj v (f.run (pt v r) t) = 0 at hn
      rw [hn] at he
      simpa [pt,z] using he
    have hd' := f.evolve z t (T-t) ht₁.le (sub_nonneg.mpr ht₂.le)
      (by rw [add_sub_cancel]; exact D.live)
    rw [add_sub_cancel,he₀,f.fixed _ (sub_nonneg.mpr ht₂.le)] at hd'
    have hbad := congrArg (proj v) (D.hit.symm.trans hd')
    rw [(coordinates D.unit _).1] at hbad
    exact (D.target.ne' (hbad.trans (by simp [proj]))).elim
  exact (D.first t ⟨ht₁,ht₂⟩ _ hn he).elim

variable {P : ℝ → ℝ} {a : ℝ}

theorem projection (S : Section f P a) (hd : f.Solves F) (hv : S.ray = pt v)
    (h : ∀ r ∈ Ioo 0 a, Data f F v r (S.time r) (P r)) : S.Projection := by
  intro r hr U hU
  have hD := h r hr.1
  obtain ⟨m,u,_,_,hb⟩ := arrival (G := fun s => s ∈ U) hD hd
    (by rw [hr.2]; exact eventually_mem_set.mpr hU)
  rw [hv]
  filter_upwards [hb] with x hx
  obtain ⟨t,ht,s,_,hs,he⟩ := hx.root hD.unit hd
  exact ⟨s,hs,t,hx.2.1.le.trans ht.1,(hx.2.2.2.2 t ht).1,he⟩

theorem of_section (S : Section f P a) (hv : S.ray = pt v) (hu : ‖v‖ = 1)
    (hf : S.First) (hr : r ∈ Ioo 0 a)
    (hs : 0 < Cycle.speed F v (S.ray r)) (ht : 0 < Cycle.speed F v (S.ray (P r))) :
    Data f F v r (S.time r) (P r) := by
  have h := S.hit r hr
  have hn := hf r hr
  rw [hv] at h hn hs ht
  exact ⟨hu,hr.1,S.time_pos hr,h.1,h.2,S.germ.positive _ hr,hn,hs,ht⟩

end Plane.Slit
