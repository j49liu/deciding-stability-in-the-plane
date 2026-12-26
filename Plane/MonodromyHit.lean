import Plane.MonodromyAngle

/-! # Persistence of a positive-time transverse hit -/

namespace Plane.Monodromy
open Evolution Slit Set Filter Topology
open scoped ComplexConjugate

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {v x y : ℂ} {T r R : ℝ}

def Regular (F : ℂ → ℂ) (v : ℂ) (R : ℝ) :=
  ∀ r ∈ Ioc 0 R, Cycle.speed F v (pt v r) ≠ 0

def Avoids (f : Evolution ℂ) (v x : ℂ) :=
  ∀ t, 0 < t → ¬ On v (f.run x t)

lemma crossing (hd : f.Solves F) (hv : ‖v‖ = 1)
    (hT : 0 ≤ T) (hl : f.live x T) (hh : f.run x T = pt v r)
    (hn : Cycle.speed F v (pt v r) ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ t in 𝓝 T, (t < T → c * side v (f.run x t) < 0) ∧
      (T < t → 0 < c * side v (f.run x t)) := by
  let c := Cycle.speed F v (pt v r)
  have h := (side_deriv (v := v) hd hT hl).const_mul c
  rw [hh] at h
  exact ⟨c,hn,Transverse.transverse h (by rw [hh,(coordinates hv _).2,mul_zero])
    (mul_self_pos.mpr hn)⟩

theorem persist (hd : f.Solves F) (hv : ‖v‖ = 1)
    (hT : 0 < T) (hl : f.live x T) (hh : f.run x T = pt v r)
    (hr : 0 < r) (hn : Cycle.speed F v (pt v r) ≠ 0) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ∃ t ∈ Ioc 0 B, f.live y t ∧ On v (f.run y t) := by
  have hc : Continuous (proj v) := by unfold proj;fun_prop
  have hs : Continuous (side v) := by unfold side;fun_prop
  let A := {p : ℂ × ℝ | f.live p.1 p.2 ∧ 0 < proj v (f.run p.1 p.2)}
  have ho : IsOpen A := (hc.comp_continuousOn f.continuous).isOpen_inter_preimage
    f.domain isOpen_Ioi
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds
    (show (x,T) ∈ A from ⟨hl,by rw [hh,(coordinates hv _).1];exact hr⟩))
  obtain ⟨c,hnc,hc'⟩ := crossing hd hv hT.le hl hh hn
  obtain ⟨a,b,ht,hs'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc'.and ((eventually_mem_set.mpr hV).and (lt_mem_nhds hT)))
  obtain ⟨l,hal,hlt⟩ := exists_between ht.1
  obtain ⟨u,htu,hub⟩ := exists_between ht.2
  have h₁ := hs' (show l ∈ Ioo a b from ⟨hal,hlt.trans ht.2⟩)
  have h₂ := hs' (show u ∈ Ioo a b from ⟨ht.1.trans htu,hub⟩)
  have cont (t : ℝ) (h : t ∈ V) : ContinuousAt (fun y => c * side v (f.run y t)) x :=
    continuousAt_const.mul (hs.continuousAt.comp (continuous_at_time
      (f := f) (x := x) (t := t)
      (hsub (show (x,t) ∈ U ×ˢ V from ⟨mem_of_mem_nhds hU,h⟩)).1))
  refine ⟨u,?_⟩
  filter_upwards [hU,(cont l h₁.2.1).tendsto.eventually (gt_mem_nhds (h₁.1.1 hlt)),
    (cont u h₂.2.1).tendsto.eventually (lt_mem_nhds (h₂.1.2 htu))] with y hy hy₁ hy₂
  have hseg (t : ℝ) (h : t ∈ Icc l u) : (y,t) ∈ A :=
    hsub (show (y,t) ∈ U ×ˢ V from ⟨hy,
      (hs' (show t ∈ Ioo a b from ⟨hal.trans_le h.1,h.2.trans_lt hub⟩)).2.1⟩)
  have h₀ : 0 < l := h₁.2.2
  have hlu := (hlt.trans htu).le
  have hcont : ContinuousOn (fun t => c * side v (f.run y t)) (Icc l u) :=
    continuousOn_const.mul (hs.comp_continuousOn ((continuous_run
      (f := f) (x := y) (T := u) (hseg u (right_mem_Icc.mpr hlu)).1).mono
      (Icc_subset_Icc_left h₀.le)))
  obtain ⟨t,ht',he⟩ := intermediate_value_Icc hlu hcont (show (0:ℝ) ∈ _ from ⟨hy₁.le,hy₂.le⟩)
  exact ⟨t,⟨h₀.trans_le ht'.1,ht'.2⟩,(hseg _ ht').1,_,(hseg _ ht').2,
    recover hv ((mul_eq_zero.mp he).resolve_left hnc)⟩

theorem avoid_cluster (hd : f.Solves F) (hv : ‖v‖ = 1) (hreg : Regular F v R)
    (h : f.Trapped x R) (havoid : Avoids f v x) (hy : MapClusterPt y atTop (f.run x)) :
    Avoids f v y := by
  rintro T hT ⟨r,hr,hh⟩
  obtain ⟨hl,hb⟩ := Cycle.trap_cluster h hy T hT.le
  rw [hh,norm_pt hv hr.le] at hb
  obtain ⟨B,hB⟩ := persist hd hv hT hl hh hr (hreg r ⟨hr,hb⟩)
  obtain ⟨s,hs,t,ht,_,ht'⟩ := frequently_atTop.mp (hy.frequently hB) 0
  have hp := add_pos_of_nonneg_of_pos hs ht.1
  apply havoid _ hp
  rwa [f.evolve _ _ _ hs ht.1.le (h _ hp.le).1]

end Plane.Monodromy
