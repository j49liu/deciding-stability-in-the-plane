import Plane.Speed
import Plane.Clock

/-! # Global attraction with undecidable local stability

A positive clock transports each test disk. The clock need not have
a uniform positive lower bound. Completeness is needed on the slowed field.
-/
noncomputable section
namespace Plane.Escape
open Plane.Evolution Index Filter Topology Set

variable (K : ℂ ≃L[ℝ] Pt) (c : ℂ → ℝ) {H : Formula} {M e : ℕ}
  {f b g : Evolution ℂ} (h : EscapeFamily H M)
  (hc : Continuous c) (hp : ∀ z, 0 < c z)
  (hs : f.Solves (scaled K c M H e)) (hf : f.ForwardComplete)

include h hc hp hs hf

theorem trace (x : ℂ) :
    ∃ (γ : ℝ → Pt) (τ : ℝ → ℝ), ODE.Solves (field M H e) (K x) γ ∧
    (∀ t, 0 ≤ t → 0 ≤ τ t ∧ K (f.run x t) = γ (τ t)) ∧ Tendsto τ atTop atTop := by
  obtain ⟨γ,hγ0,hγ⟩ := h.complete e (K x)
  have hx (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun s => K (f.run x s)) ((c ∘ K.symm) (K (f.run x t)) •
        field M H e (K (f.run x t))) t := by
    have hd := K.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hs x t ht (hf x t ht))
    simpa only [scaled, ContinuousLinearEquiv.coe_coe, map_smul, Function.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply] using! hd
  obtain ⟨τ,ht,hτ⟩ := TimeChange.clock (locallyLipschitz h.score M e)
    (hc.comp K.symm.continuous) (fun z => hp _) (X := fun s => K (f.run x s))
    (Y := γ) (by simp [hγ0,f.start]) hx hγ
  exact ⟨γ,τ,⟨hγ0,fun t _ => (hγ t).hasDerivWithinAt⟩,ht,hτ⟩

theorem original_stable : f.LS := by
  intro ε hε
  obtain ⟨r,hr,h1⟩ := Metric.continuousAt_iff.mp (K.symm.continuousAt (x := 0)) ε hε
  obtain ⟨s,hs',h2⟩ := h.stable e r hr
  obtain ⟨δ,hδ,h3⟩ := Metric.continuousAt_iff.mp (K.continuousAt (x := 0)) s hs'
  refine ⟨δ,hδ,fun x hx t ht => ⟨hf x t ht,?_⟩⟩
  obtain ⟨γ,τ,hγ,hrun,_⟩ := trace K c h hc hp hs hf x
  have he := (h2 (K x) (by simpa using h3 (show dist x 0 < δ by simpa using hx))).2
    γ hγ _ (hrun t ht).1
  rw [← (hrun t ht).2] at he
  simpa using h1 (show dist (K (f.run x t)) 0 < r by simpa using he)

theorem original_gas (he : Total e) : f.GAS := by
  refine ⟨original_stable K c h hc hp hs hf,fun x => ⟨hf x,?_⟩⟩
  obtain ⟨γ,τ,hγ,hrun,hτ⟩ := trace K c h hc hp hs hf x
  obtain ⟨η,hη,ht⟩ := ((h.gas e).mpr he).2 (K x)
  have ht' : Tendsto γ atTop (𝓝 0) := ht.congr' ((eventually_ge_atTop (0 : ℝ)).mono
    fun t h0 => hη.unique hγ (locallyLipschitz h.score M e) h0)
  have ht'' := (K.symm.continuous.tendsto 0).comp (ht'.comp hτ)
  rw [map_zero] at ht''
  refine ht''.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t h0 => ?_)
  simp only [Function.comp_apply,← (hrun t h0).2,ContinuousLinearEquiv.symm_apply_apply]


theorem original_escape (he : ¬ Total e) :
    ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ 0 ∉ U ∧ ∀ x ∈ U, f.Escapes x := by
  obtain ⟨j,hj⟩ := not_forall.mp he
  let z : Pt := ![24,(Heights.b j:ℝ)]
  let U := K ⁻¹' Metric.ball z (1/1000)
  have escape (x : ℂ) (hx : x ∈ U) : f.Escapes x := by
    obtain ⟨γ,τ,hγ,hrun,hτ⟩ := trace K c h hc hp hs hf x
    have hd : dist (K x) z < 1/1000 := hx
    have hu := ((h.disks e j _ _ hd.le hγ).2 hj).comp hτ
    refine ⟨hf x,tendsto_atTop.mpr fun R => ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      hu.eventually (eventually_gt_atTop (‖K.toContinuousLinearMap‖ * R))] with t ht hgt
    change ‖K.toContinuousLinearMap‖ * R < ‖γ (τ t)‖ at hgt
    rw [← (hrun t ht).2] at hgt
    by_contra! hh
    exact hgt.not_ge ((K.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hh.le (norm_nonneg _)))
  refine ⟨U, Metric.isOpen_ball.preimage K.continuous,
    ⟨K.symm z,by simp [U]⟩,?_,escape⟩
  intro hz
  obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((escape 0 hz).2.eventually (eventually_gt_atTop (0 : ℝ)))).exists
  simp [f.fixed _ ht] at ht'

theorem original_iff : f.GAS ↔ Total e := by
  refine ⟨fun hgas => ?_,original_gas K c h hc hp hs hf⟩
  by_contra he
  obtain ⟨U,_,⟨x,hx⟩,_,hu⟩ := original_escape K c h hc hp hs hf he
  have ht := (hgas.2 x).2.norm
  rw [norm_zero] at ht
  obtain ⟨t,h1,h2⟩ := ((ht.eventually (gt_mem_nhds zero_lt_one)).and
    ((hu x hx).2.eventually (eventually_gt_atTop (1 : ℝ)))).exists
  exact h1.not_ge h2.le

omit hf in
theorem inverted_test (sb : b.Solves (fun z => -scaled K c M H e z)) (iv : Inverted f b g) :
    (∀ x, g.Attracted x) ∧ (g.LS ↔ Total e) ∧ (g.LAS ↔ Total e) ∧ (g.GAS ↔ Total e) ∧
    (¬ Total e → ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, g.Homoclinic x) := by
  have rev := reverse_escape K c h hp sb iv.backward
  have hiff := original_iff K c h hc hp hs iv.original
  have no := original_escape K c h hc hp hs iv.original
  have equivs := iv.equivalences rev fun hn => by
    obtain ⟨U,_,⟨x,hx⟩,hz,hu⟩ := no (mt hiff.mpr hn)
    exact ⟨x,fun hx0 => hz (hx0 ▸ hx),hu _ hx⟩
  refine ⟨iv.attracted_all rev,equivs.1.trans hiff,equivs.2.1.trans hiff,
    equivs.2.2.trans hiff,fun hn => ?_⟩
  obtain ⟨U,ho,hne,hz,hes⟩ := no hn
  exact iv.open_homoclinic rev ho hne hz hes

end Plane.Escape
