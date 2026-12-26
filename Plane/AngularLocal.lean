import Plane.AngularProbe

/-! # Local hyperbolicity without a supplied isolating radius -/

noncomputable section
namespace Plane.Angular
open Real Set Scalar Numeric Euler Euler.Net Probe Filter Topology
open Probe.Exit (Ratio number)
open Spiral (axis P)
open Escape (coords)

theorem ls_iff (f : Evolution ℂ) : f.LS ↔ (pointFlow f).LS := by
  constructor
  · intro h ε he
    obtain ⟨δ,hd,hδ⟩ := h ε he
    refine ⟨δ/2,half_pos hd,fun x hx t ht => ?_⟩
    have hu := hδ (coords.symm x) (by linarith [norm_uncoords x]) t ht
    exact ⟨hu.1,(norm_coords _).trans_lt hu.2⟩
  · intro h ε he
    obtain ⟨δ,hd,hδ⟩ := h _ (half_pos he)
    refine ⟨δ,hd,fun z hz t ht => ?_⟩
    have hu := hδ (coords z) ((norm_coords z).trans_lt hz) t ht
    rw [pointFlow_live,pointFlow_run] at hu
    have hh := norm_uncoords (coords (f.run z t))
    rw [coords.symm_apply_apply] at hh
    exact ⟨hu.1,by linarith [hu.2]⟩

theorem las_iff (f : Evolution ℂ) : f.LAS ↔ (pointFlow f).LAS := by
  constructor
  · rintro ⟨hs,δ,hd,hδ⟩
    refine ⟨(ls_iff f).mp hs,δ/2,half_pos hd,fun x hx => ?_⟩
    have hu := hδ (coords.symm x) (by linarith [norm_uncoords x])
    refine ⟨hu.1,?_⟩
    change Tendsto (coords ∘ f.run (coords.symm x)) atTop (𝓝 0)
    simpa only [map_zero] using coords.continuous.continuousAt.tendsto.comp hu.2
  · rintro ⟨hs,δ,hd,hδ⟩
    refine ⟨(ls_iff f).mpr hs,δ,hd,fun z hz => ?_⟩
    have hu := hδ (coords z) ((norm_coords z).trans_lt hz)
    refine ⟨fun t ht => (pointFlow_live f z t).mp (hu.1 t ht),?_⟩
    simpa only [Function.comp_def,pointFlow_run,coords.symm_apply_apply,map_zero]
      using coords.symm.continuous.continuousAt.tendsto.comp hu.2

theorem ratio_of_pos {q : ℚ} (hq : 0 < (q:ℝ)) : ∃ u, number u = q := by
  have h : 0 ≤ q := by exact_mod_cast hq.le
  have h' : (q.num.toNat:ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)
  exact ⟨(q.num.toNat,q.den),by simp only [number,h',Rat.cast_def]⟩

def Small (f : Evolution Pt) (outer : Bool) (n : ℕ) :=
  ∃ q : Ratio, number q < 1/((n:ℝ)+1) ∧ Sign f outer (number q)

theorem often_iff {f : Evolution Pt} {a : ℝ} (g : Return.Germ (P f) a) (outer : Bool) :
    Return.Often (fun r => if outer then r < P f r else P f r < r) ↔
    ∀ n, Small f outer n := by
  obtain ⟨δ,hd,hδ⟩ := f.small_for_finite_time (2*π) one_pos
  let p (r : ℝ) := if outer then r < P f r else P f r < r
  have ho (r : ℝ) (hr : r ∈ Ioo 0 a) (hp : p r) : ∀ᶠ s in 𝓝 r, p s := by
    have hu := (g.cont.continuousAt (isOpen_Ioo.mem_nhds hr)).tendsto
    unfold p at hp ⊢
    cases outer
    · exact hu.eventually_lt tendsto_id hp
    · exact tendsto_id.eventually_lt hu hp
  constructor
  · intro h n
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (lt_min hd (by positivity : (0:ℝ) < 1/((n:ℝ)+1)))
    obtain ⟨q,hq,hq'⟩ := (Return.often_iff_witness g.radius ho).mp h k
    obtain ⟨v,hv⟩ := ratio_of_pos hq.1
    obtain ⟨hδ',hn⟩ := lt_min_iff.mp (((lt_min_iff.mp hq.2).2).trans hk)
    have hl := (hδ (axis q) (by rw [Spiral.axis_norm hq.1.le]; exact hδ') _
      (right_mem_Icc.mpr two_pi_pos.le)).1
    exact ⟨v,by rw [hv]; exact ⟨hn,hq.1,hl,hq'⟩⟩
  · intro h ε he
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
    obtain ⟨q,hq,hp,_,hv⟩ := h n
    exact ⟨_,⟨hp,hq.trans hn⟩,hv⟩

def Hyper (f : Evolution ℂ) :=
  Return.Near fun r => P (pointFlow f) r = r → Return.Hyperbolic (P (pointFlow f)) r

theorem local_iff {f b : Evolution ℂ} {F : ℂ → ℂ}
    (ha : Spiral.Angular (pointField F)) (hf : f.Solves F) (hr : f.Reverses b)
    (hh : Hyper f) :
    (f.LS ↔ ∀ n, Small (pointFlow f) false n) ∧
    (f.LAS ↔ ¬ ∀ n, Small (pointFlow f) true n) := by
  obtain ⟨a,⟨s⟩⟩ := Spiral.section_exists ha (point_traces hf) (point_reverses hr)
  have ht := s.germ.hyperbolic hh
  rw [ls_iff,las_iff,s.ls_iff,s.las_iff,ht.1,ht.2]
  exact ⟨often_iff s.germ false,not_congr (often_iff s.germ true)⟩

end Plane.Angular
