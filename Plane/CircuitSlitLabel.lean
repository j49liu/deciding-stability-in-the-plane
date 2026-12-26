import Plane.CircuitTracks
import Plane.MonodromyShrink

/-! # First-hit labels in the slit plane -/

noncomputable section
namespace Plane.Foliate.Circuit
open Set Filter Topology Evolution Monodromy

def slit (v z : ℂ) := z ≠ 0 ∧ ¬ On v z

/-- The first strictly positive hit. A point with no first hit gets label zero. -/
def label (f : Evolution ℂ) (v z : ℂ) : ℝ := by
  classical
  exact if h : ∃ t, First f v z t then ‖f.run z h.choose‖ else 0

variable {f : Evolution ℂ} {v z : ℂ} {T t : ℝ}

theorem label_first (h : First f v z T) : label f v z = ‖f.run z T‖ := by
  have he : ∃ t, First f v z t := ⟨_,h⟩
  have hu : he.choose = T := by
    have h' := he.choose_spec
    exact le_antisymm (le_of_not_gt fun ht => h'.avoid _ ⟨h.pos,ht⟩ h.onRay)
      (le_of_not_gt fun ht => h.avoid _ ⟨h'.pos,ht⟩ h'.onRay)
  rw [label,dite_eq_left he,hu]

theorem label_run (ht : 0 ≤ t) (hl : f.live z t)
    (ha : ∀ u ∈ Ioc 0 t, ¬ On v (f.run z u)) :
    label f v z = label f v (f.run z t) := by
  by_cases h : ∃ s, First f v (f.run z t) s
  · obtain ⟨s,hs⟩ := h
    have hls := (f.existence _ _ _ ht hs.pos.le).mpr ⟨hl,hs.live⟩
    have hr := f.evolve _ _ _ ht hs.pos.le hls
    have h' : First f v z (t+s) := by
      refine ⟨add_pos_of_nonneg_of_pos ht hs.pos,hls,hr.symm ▸ hs.onRay,?_⟩
      intro u hu
      rcases le_or_gt u t with hut|hut
      · exact ha u ⟨hu.1,hut⟩
      have hv := f.evolve z t (u-t) ht (sub_nonneg.mpr hut.le)
        (by simpa using live_mono hls (Ioo_subset_Icc_self hu))
      rw [add_sub_cancel] at hv
      rw [hv]
      exact hs.avoid _ ⟨sub_pos.mpr hut,by linarith [hu.2]⟩
    rw [label_first h',label_first hs,hr]
  have h' : ¬ ∃ s, First f v z s := by
    rintro ⟨s,hs⟩
    have hts : t < s := lt_of_not_ge fun hle => ha _ ⟨hs.pos,hle⟩ hs.onRay
    have hls : f.live z (t+(s-t)) := by simpa using hs.live
    have hr := f.evolve _ _ _ ht (sub_nonneg.mpr hts.le) hls
    rw [add_sub_cancel] at hr
    refine h ⟨s-t,sub_pos.mpr hts,((f.existence _ _ _ ht
      (sub_nonneg.mpr hts.le)).mp hls).2,hr ▸ hs.onRay,?_⟩
    intro u hu
    have hv : t+u ∈ Ioo 0 s := ⟨add_pos_of_nonneg_of_pos ht hu.1,by linarith [hu.2]⟩
    rw [← f.evolve _ _ _ ht hu.1.le (live_mono hs.live (Ioo_subset_Icc_self hv))]
    exact hs.avoid _ hv
  rw [label,dite_eq_right h',label,dite_eq_right h]

theorem slit_open (hv : ‖v‖ = 1) (hz : slit v z) : ∀ᶠ w in 𝓝 z, slit v w := by
  have h : z ∉ {w | Slit.side v w = 0 ∧ 0 ≤ Slit.proj v w} :=
    mt (miss_closed hv hz.1).mpr hz.2
  filter_upwards [eventually_ne_nhds hz.1,(closed_slit v).isOpen_compl.eventually_mem h]
    with w hw hn
  exact ⟨hw,mt (miss_closed hv hw).mp hn⟩

end Plane.Foliate.Circuit
