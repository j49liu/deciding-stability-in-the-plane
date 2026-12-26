import Plane.SectorSeparate
import Plane.SectorFanAngle

/-! # A fan representing a finite family of analytic half-branches -/
noncomputable section
namespace Plane.Sector
open Filter Topology Set

/-- If arbitrarily small circles meet two different arms, the reduced
family has at least one arm besides the distinguished slit. -/
theorem fan_of_list (L : List (ℝ → ℂ))
    (h : ∀ v ∈ L, ∃ γ a, Radial γ v a ∧ AnalyticAt ℝ γ 0)
    (ht : ∃ᶠ r in 𝓝[>] (0:ℝ), ∃ v ∈ L, ∃ w ∈ L, v r ≠ w r) :
    ∃ (R : ℝ) (m : ℕ) (P : Fan (Fin m) R), 0 < R ∧ 0 < m ∧
      P.base ∈ L ∧ (∀ i, P.arm i ∈ L) ∧
      ∀ r ∈ Ioo 0 R, ∀ z, (∃ v ∈ L, z = v r) ↔ z = P.base r ∨ ∃ i, z = P.arm i r := by
  have hd (v : ℝ → ℂ) (hv : v ∈ L) :
      Ramified v ∧ ContinuousOn v (Ici 0) ∧ (∀ r, 0 ≤ r → ‖v r‖ = 1) := by
    obtain ⟨γ,a,hγ,ha⟩ := h v hv
    exact ⟨hγ.ramified ha,hγ.continuous,hγ.unit⟩
  obtain ⟨M,hM,_,he⟩ := reduce L (fun _ hv => (hd _ hv).1)
  obtain ⟨s,⟨v,hv,w,hw,hvw⟩,_,hs⟩ := (ht.and_eventually he).exists
  have hv' : v s ∈ M.map (· s) := (hs _).mp (List.mem_map_of_mem hv)
  have hw' : w s ∈ M.map (· s) := (hs _).mp (List.mem_map_of_mem hw)
  cases M with
  | nil => simp at hv'
  | cons u M =>
    have hm : 0 < M.length := by
      apply List.length_pos_iff.mpr
      intro hnil
      rw [hnil] at hv' hw'
      simp only [List.map_cons,List.map_nil,List.mem_singleton] at hv' hw'
      exact hvw (hv'.trans hw'.symm)
    obtain ⟨R,hR,hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
    have hu := hM.subset List.mem_cons_self
    have hi (i : Fin M.length) : M.get i ∈ L :=
      hM.subset (List.mem_cons_of_mem _ (M.get_mem i))
    have hh (r : ℝ) (hr : r ∈ Ioo 0 R) :
        u r ∉ M.map (· r) ∧ (M.map (· r)).Nodup :=
      List.nodup_cons.mp (hI ⟨hr.1,hr.2.le⟩).1
    have hj (r : ℝ) (hr : r ∈ Ioo 0 R) : Function.Injective (fun i => M.get i r) := by
      have hn := (hh r hr).2
      intro i j hij
      exact (List.Nodup.of_map _ hn).get_inj_iff.mp
        (List.inj_on_of_nodup_map hn (M.get_mem i) (M.get_mem j) hij)
    let P : Fan (Fin M.length) R := {
      base := u
      arm := M.get
      curve := (hd _ hu).2.1
      unit := (hd _ hu).2.2
      curves := fun i => (hd _ (hi i)).2.1.mono fun _ hr => hr.1.le
      units := fun i r hr => (hd _ (hi i)).2.2 r hr.1.le
      different := fun i r hr h => (hh r hr).1 (List.mem_map.mpr ⟨_,M.get_mem i,h⟩)
      distinct := hj }
    refine ⟨R,M.length,P,hR,hm,hu,hi,fun r hr z => ?_⟩
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hq' : q r ∈ (u::M).map (· r) :=
        ((hI ⟨hr.1,hr.2.le⟩).2 _).mp (List.mem_map_of_mem hq)
      rcases List.mem_cons.mp hq' with hqu|hqm
      · exact .inl hqu
      obtain ⟨u',hu',he'⟩ := List.mem_map.mp hqm
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu'
      exact .inr ⟨i,he'.symm⟩
    rintro (hz|⟨i,hz⟩)
    · exact ⟨u,hu,hz⟩
    · exact ⟨M.get i,hi i,hz⟩

end Plane.Sector
