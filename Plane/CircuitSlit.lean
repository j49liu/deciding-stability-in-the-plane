import Plane.CircuitSlitBox
import Plane.OscComplete
import Plane.OscArc

/-! # Comparing the boundary and interior labels of a slit

A path with continuous positive speed is an actual forward orbit up
to a strictly increasing change of time. In particular an arc ending
on the slit identifies a first hit, and an arc leaving it preserves the
first-hit label, including when the next return does not exist.
-/

noncomputable section
namespace Plane.Foliate.Circuit
open Set Filter Topology Evolution Monodromy

variable {f : Evolution ℂ} {F : ℂ → ℂ} {x v : ℂ} {T : ℝ} {c : ℝ → ℝ} {z : ℝ → ℂ}

private theorem follows_arc (hd : f.Solves F) (hf : LocallyLipschitz F)
    (ht : 0 ≤ T) (h : LocalFlow.Arc F x T z) :
    f.live x T ∧ EqOn (f.run x) z (Icc 0 T) := by
  have hc (u : ℝ) (hu : u ∈ Icc 0 T) (hl : f.live x u) : f.run x u = z u := by
    have h' : LocalFlow.Arc F x u (f.run x) := by
      refine ⟨f.start _,?_⟩
      intro t ht
      rw [uIcc_of_le hu.1] at ht
      exact hd x _ ht.1 (live_mono hl ht)
    exact h'.unique (h.restrict (by rwa [uIcc_of_le ht])) hf right_mem_uIcc
  obtain ⟨B,hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn h.continuous
  have hl : f.live x T := by
    refine live_of_finite_bound (R := B) ht ?_
    intro u hu hlu
    rw [hc u hu hlu]
    exact hB _ (by rwa [uIcc_of_le ht])
  exact ⟨hl,fun _ hu => hc _ hu (live_mono hl hu)⟩

theorem retime (hd : f.Solves F) (hf : LocallyLipschitz F) (ht : 0 < T)
    (hc : ContinuousOn c (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < c t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (c t • F (z t)) t) :
    ∃ t > 0, f.live (z 0) t ∧ f.run (z 0) t = z T ∧
      ∀ u ∈ Ioo 0 t, ∃ s ∈ Ioo 0 T, f.run (z 0) u = z s := by
  let p (u : ℝ) := max 0 (min T u)
  have hs (u : ℝ) : p u ∈ Icc 0 T :=
    ⟨le_max_left ..,max_le ht.le (min_le_left ..)⟩
  let g (u : ℝ) := c (p u)
  have hg : Continuous g := hc.comp_continuous (by unfold p; fun_prop) hs
  have hg' (u : ℝ) (hu : u ∈ Icc 0 T) : g u = c u := by
    simp [g,p,min_eq_right hu.2,max_eq_right hu.1]
  have hgp (u : ℝ) : 0 < g u := hp _ (hs u)
  let τ (u : ℝ) := ∫ s in (0:ℝ)..u, g s
  have hτ (u : ℝ) : HasStrictDerivAt τ (g u) u := hg.integral_hasStrictDerivAt 0 u
  have hm : StrictMono τ := strictMono_of_deriv_pos fun u => by
    rw [(hτ u).hasDerivAt.deriv]
    exact hgp _
  have h₀ : τ 0 = 0 := by simp [τ]
  have h₁ : 0 < τ T := h₀ ▸ hm ht
  let σ := Function.invFun τ
  have hinv (u : ℝ) : σ (τ u) = u := Function.leftInverse_invFun hm.injective u
  have hd' (u : ℝ) : HasDerivAt σ (g u)⁻¹ (τ u) :=
    ((hτ u).to_local_left_inverse (hgp u).ne' (Eventually.of_forall hinv)).hasDerivAt
  have hct : Continuous τ := continuous_iff_continuousAt.mpr fun s =>
    (hτ s).hasDerivAt.continuousAt
  have hτz : LocalFlow.Arc F (z 0) (τ T) (z ∘ σ) := by
    refine ⟨by simp only [Function.comp_apply,show σ 0 = 0 by simpa only [h₀] using hinv 0],?_⟩
    intro u hu
    rw [uIcc_of_le h₁.le,← h₀] at hu
    obtain ⟨s,hs',rfl⟩ := intermediate_value_Icc ht.le hct.continuousOn hu
    have hγ : HasDerivAt z (g s • F (z s)) (σ (τ s)) := by
      rw [hinv,hg' s hs']
      exact hz s hs'
    simpa only [Function.comp_apply,hinv,inv_smul_smul₀ (hgp s).ne'] using
      hγ.scomp (τ s) (hd' s)
  obtain ⟨hl,he⟩ := follows_arc hd hf h₁.le hτz
  refine ⟨τ T,h₁,hl,?_,?_⟩
  · simpa only [Function.comp_apply,hinv] using he (right_mem_Icc.mpr h₁.le)
  intro u hu
  have hu' := he (Ioo_subset_Icc_self hu)
  rw [← h₀] at hu
  obtain ⟨s,hs',rfl⟩ := intermediate_value_Icc ht.le hct.continuousOn (Ioo_subset_Icc_self hu)
  exact ⟨s,⟨hm.lt_iff_lt.mp hu.1,hm.lt_iff_lt.mp hu.2⟩,
    by simpa only [Function.comp_apply,hinv] using hu'⟩

theorem label_depart (hd : f.Solves F) (hf : LocallyLipschitz F) (ht : 0 < T)
    (hc : ContinuousOn c (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < c t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (c t • F (z t)) t)
    (ha : ∀ t ∈ Ioc 0 T, ¬ On v (z t)) :
    label f v (z 0) = label f v (z T) := by
  obtain ⟨t,ht',hl,he,hu⟩ := retime hd hf ht hc hp hz
  rw [← he]
  refine label_run ht'.le hl ?_
  intro u h
  rcases h.2.eq_or_lt with h'|h'
  · rw [h',he]
    exact ha T ⟨ht,le_rfl⟩
  obtain ⟨s,hs,he'⟩ := hu u ⟨h.1,h'⟩
  rw [he']
  exact ha s ⟨hs.1,hs.2.le⟩

theorem label_arrive (hd : f.Solves F) (hf : LocallyLipschitz F) (ht : 0 < T)
    (hc : ContinuousOn c (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < c t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (c t • F (z t)) t)
    (ha : ∀ t ∈ Ioo 0 T, ¬ On v (z t)) (he : On v (z T)) :
    label f v (z 0) = ‖z T‖ := by
  obtain ⟨t,ht',hl,he',hu⟩ := retime hd hf ht hc hp hz
  have h : First f v (z 0) t := by
    refine ⟨ht',hl,he'.symm ▸ he,?_⟩
    intro u h
    obtain ⟨s,hs,he''⟩ := hu u h
    rw [he'']
    exact ha s hs
  rw [label_first h,he']

theorem label_reverse (hd : f.Solves F) (hf : LocallyLipschitz F) (ht : 0 < T)
    (hc : ContinuousOn c (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < c t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z ((-c t) • F (z t)) t)
    (ha : ∀ t ∈ Ioo 0 T, ¬ On v (z t)) (he : On v (z 0)) :
    label f v (z T) = ‖z 0‖ := by
  have hs (u : ℝ) (hu : u ∈ Icc 0 T) : T-u ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
  have h := label_arrive hd hf ht (c := fun u => c (T-u)) (z := fun u => z (T-u)) (v := v)
    (hc.comp (continuous_const.sub continuous_id).continuousOn hs)
    (fun u hu => hp _ (hs u hu)) (by
      intro u hu
      simpa [Function.comp_def] using
        (hz _ (hs u hu)).scomp u ((hasDerivAt_id' u).const_sub T))
    (fun u hu => ha _ ⟨sub_pos.mpr hu.2,sub_lt_self _ hu.1⟩) (by simpa using he)
  simpa using h

end Plane.Foliate.Circuit
