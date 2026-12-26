import Plane.SectorLimitTest

/-! # Selecting the side of a stationary curve by a radial sign -/

noncomputable section
namespace Plane.Sector
open Set Filter Topology Metric LocalFlow

variable {X : ℂ → ℂ} {b : Evolution ℂ} {S : Set ℂ} {z : ℂ} {R r : ℝ}

/-- At moving points in S the original field runs in the opposite
direction to b. The scalar identity holds on the entire punctured disk. -/
structure Choice (X : ℂ → ℂ) (r : ℝ) (S : Set ℂ) (b : Evolution ℂ) where
  d : Evolution ℂ
  B : ℂ → ℂ
  c : ℂ → ℝ
  reverse : b.Reverses d
  complete : b.ForwardComplete
  solves : b.Solves B
  back : d.Solves (-B)
  cont : Continuous B
  analytic : AnalyticAt ℝ B 0
  ne : ∀ z, z ≠ 0 → ‖z‖ < r → B z ≠ 0
  eq : ∀ z, z ≠ 0 → ‖z‖ < r → X z = c z • B z
  sign : ∀ z ∈ S, c z < 0

theorem Reduction.choice {D : Reduction X R} (ho : D.Oriented S b) (hle : r ≤ R) :
    Nonempty (Choice X r S b) := by
  rcases ho with ⟨h,rfl⟩|⟨h,rfl⟩
  · refine ⟨D.pos.back,D.pos.F,D.c,D.pos.reverses,D.pos.complete,D.pos.solves,
      evolution_solves_lip D.pos.lip.neg _,D.pos.lip.continuous,
      D.analytic.congr D.pos.eq.symm,?_,?_,h⟩
    · intro z hn hr
      obtain ⟨_,_,hne,he,_⟩ := D.data z hn (hr.trans_le hle)
      exact he.trans_ne hne
    intro z hn hr
    obtain ⟨_,hx,_,he,_⟩ := D.data z hn (hr.trans_le hle)
    rw [hx,he]
  refine ⟨D.neg.back,D.neg.F,-D.c,D.neg.reverses,D.neg.complete,D.neg.solves,
    evolution_solves_lip D.neg.lip.neg _,D.neg.lip.continuous,
    D.analytic.neg.congr D.neg.eq.symm,?_,?_,fun z hz => neg_neg_of_pos (h z hz)⟩
  · intro z hn hr
    obtain ⟨_,_,hne,_,he⟩ := D.data z hn (hr.trans_le hle)
    exact he.trans_ne (neg_ne_zero.mpr hne)
  intro z hn hr
  obtain ⟨_,hx,_,_,he⟩ := D.data z hn (hr.trans_le hle)
  rw [hx,he,Pi.neg_apply,neg_smul,smul_neg,neg_neg]

namespace Choice
variable (M : Choice X r S b)

theorem near (hn : z ≠ 0) (hr : ‖z‖ < r) :
    ∀ᶠ y in 𝓝 z, X y = M.c y • M.B y := by
  filter_upwards [eventually_ne_nhds hn,(continuous_norm.tendsto z).eventually
    (gt_mem_nhds hr)] with y hy hy' using M.eq y hy hy'

theorem sign_iff (hz : z ∈ S) (hn : z ≠ 0) (hr : ‖z‖ < r) :
    z ∈ Outward X ↔ inner ℝ z (M.B z) < 0 := by
  change 0 < inner ℝ z (X z) ↔ _
  rw [M.eq z hn hr,real_inner_smul_right]
  have h := M.sign z hz
  exact ⟨fun h' => lt_of_not_ge (fun ha => h'.not_ge (mul_nonpos_of_nonpos_of_nonneg h.le ha)),
    fun h' => mul_pos_of_neg_of_neg h h'⟩

theorem active (hz : z ∈ Sliding X M.B S) (hn : z ≠ 0) (hr : ‖z‖ < r)
    (hx : X z = 0) : Active X z := by
  refine ⟨hx,hz.2.1.along M.cont.continuousAt (M.ne _ hn hr) (M.near hn hr),?_⟩
  have hc : Continuous (fun y => inner ℝ y (M.B y)) := continuous_id.inner M.cont
  apply mem_closure_iff_frequently.mpr
  apply ((mem_closure_iff_frequently.mp hz.1.1).and_eventually
    ((eventually_ne_nhds hn).and (((continuous_norm.tendsto z).eventually
      (gt_mem_nhds hr)).and ((hc.tendsto z).eventually (gt_mem_nhds hz.2.2))))).mono
  intro y h
  exact (M.sign_iff h.1 h.2.1 h.2.2.1).mpr h.2.2.2

theorem sliding (hz : z ∈ frontier S) (hn : z ≠ 0) (hr : ‖z‖ < r)
    (hx : Active X z) (hu : z ∈ closure (S ∩ Outward X))
    (ht : ∀ B : ℂ → ℂ, Tangent X B z → B z ≠ 0 → inner ℝ z (B z) ≠ 0) :
    z ∈ Sliding X M.B S := by
  have h := hx.tangent M.cont.continuousAt (M.near hn hr)
  refine ⟨hz,h,lt_of_le_of_ne ?_ (ht _ h (M.ne _ hn hr))⟩
  by_contra! hp
  have hc : Continuous (fun y => inner ℝ y (M.B y)) := continuous_id.inner M.cont
  obtain ⟨y,⟨hy,ho⟩,hy₁,hy₂,hy₃⟩ := ((mem_closure_iff_frequently.mp hu).and_eventually
    ((eventually_ne_nhds hn).and (((continuous_norm.tendsto z).eventually
      (gt_mem_nhds hr)).and ((hc.tendsto z).eventually (lt_mem_nhds hp))))).exists
  exact (M.sign_iff hy hy₁ hy₂).mp ho |>.not_ge hy₃.le

end Choice
end Plane.Sector
