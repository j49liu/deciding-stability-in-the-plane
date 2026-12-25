import Plane.CycleSound

/-! # Every transverse periodic point admits a rational time window -/

noncomputable section
namespace Plane.Cycle
open Set Filter Topology Evolution
open scoped ComplexConjugate

variable {f : Evolution ℂ} {F : ℂ → ℂ} {U : Set ℂ} {a b t T : ℝ} {x v : ℂ}

lemma chart_coords {l : Line} (hd : f.Solves F) (ht : 0 < T) (hl : f.live l.1 T)
    (he : f.run l.1 T = l.1) (hs : 0 < speed F l.2 l.1) :
    ∀ᶠ t in 𝓝 T, (t < T → H f l t < 0) ∧ (T < t → 0 < H f l t) := by
  have hz : H f l T = 0 := by simp [H,effect,he]
  have h := derivative (l := l) hd ht.le hl
  rw [he] at h
  have hh := eventually_nhdsWithin_iff.mp (h.tendsto_slope.eventually (lt_mem_nhds hs))
  filter_upwards [hh] with t hi
  by_cases hn : t = T
  · subst t; simp
  have hm := hi hn
  rw [slope_def_field,hz,sub_zero] at hm
  constructor
  · intro hlt
    exact (div_pos_iff.mp hm).resolve_left (fun h => (sub_neg.mpr hlt).not_ge h.2.le) |>.1
  · intro hlt
    exact (div_pos_iff.mp hm).resolve_right (fun h => (sub_pos.mpr hlt).not_ge h.2.le) |>.1

lemma live_all (ht : 0 < T) (hl : f.live x T) (he : f.run x T = x) :
    ∀ s ≥ 0, f.live x s := by
  intro s hs
  obtain ⟨R,hR,hr⟩ := (show f.Returns x from ⟨T,ht,hl,he⟩).repeat
  obtain ⟨n,hn⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const hR).eventually
    (eventually_ge_atTop s)).exists
  exact live_mono (hr n).1 ⟨hs,hn⟩

theorem window_exists (hc : Continuous F) (hd : f.Solves F) (hx : x ≠ 0)
    (ht : 0 < T) (hl : f.live x T) (he : f.run x T = x)
    (hs : 0 < speed F v x) (hu : ∀ t ≥ 0, f.run x t ∈ U) :
    ∃ a b : ℚ, T ∈ Ioo (a:ℝ) (b:ℝ) ∧ Window f F U a b (x,v) := by
  have hv : v ≠ 0 := by rintro rfl; simp [speed] at hs
  let l : Line := (x,v)
  have hs' : 0 < speed F l.2 (f.run l.1 T) := by simpa [l,he] using hs
  have hv' : ContinuousAt (fun t => speed F l.2 (f.run l.1 t)) T :=
    ((cont_speed hc).continuousAt (open_domain.mem_nhds (show (l,T) ∈ domain f from hl))).comp
      (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨A,B,hT,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (((hv'.tendsto.eventually (lt_mem_nhds hs')).and (chart_coords (l := l) hd ht hl he hs)).and
      (lt_mem_nhds ht))
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hT.1
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn hT.2
  have hab := ha'.trans hb
  have hm := hsub (show (a:ℝ) ∈ Ioo A B from ⟨ha,ha'.trans hT.2⟩)
  have hn := hsub (show (b:ℝ) ∈ Ioo A B from ⟨hT.1.trans hb,hb'⟩)
  exact ⟨a,b,⟨ha',hb⟩,hm.2,hab,hx,hv,fun t ht' => ⟨live_all ht hl he t ht'.1,hu t ht'.1⟩,
    hm.1.2.1 ha',hn.1.2.2 hb,fun t ht' =>
      (hsub (show t ∈ Ioo A B from ⟨ha.trans_le ht'.1,ht'.2.trans_lt hb'⟩)).1.1⟩

end Plane.Cycle
