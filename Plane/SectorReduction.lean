import Plane.SectorModel

/-! # The two orientations of the divided field -/
noncomputable section
namespace Plane.Sector
open Monodromy Set Metric Filter Topology

structure Reduction (X : ℂ → ℂ) (R : ℝ) where
  M : Model X
  W : ℂ → ℂ
  pos : Model W
  neg : Model (-W)
  c : ℂ → ℝ
  analytic : AnalyticAt ℝ W 0
  eq : ∀ z, ‖z‖ < R → M.F z = X z
  data : ∀ z, z ≠ 0 → ‖z‖ < R → ContinuousAt c z ∧ X z = c z • W z ∧
      W z ≠ 0 ∧ pos.F z = W z ∧ neg.F z = -W z

variable {X : ℂ → ℂ} {R r : ℝ}

theorem reduction (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hn : ¬ X =ᶠ[𝓝 0] 0) :
    ∃ R > 0, Nonempty (Reduction X R) := by
  obtain ⟨h,G,hh,hg,he⟩ := Divide.primitive ha hz hn
  let W := fun z : ℂ => ‖z‖^2 • G z
  have hw : AnalyticAt ℝ W 0 := by
    have hq : AnalyticAt ℝ (fun z : ℂ => ‖z‖^2) 0 := by
      simp_rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      exact ((Complex.reCLM.analyticAt _).mul (Complex.reCLM.analyticAt _)).add
        ((Complex.imCLM.analyticAt _).mul (Complex.imCLM.analyticAt _))
    exact hq.smul hg
  have hw₀ : W 0 = 0 := by simp [W]
  obtain ⟨M⟩ := model ha hz
  obtain ⟨P⟩ := model hw hw₀
  obtain ⟨N⟩ := model hw.neg (by simp [hw₀])
  obtain ⟨R,hR,hu⟩ := Metric.eventually_nhds_iff.mp
    (M.eq.and (hh.eventually_analyticAt.and (he.and (P.eq.and N.eq))))
  have hd {z : ℂ} (h : ‖z‖ < R) := hu (y := z) (by simpa using h)
  refine ⟨R,hR,⟨M,W,P,N,fun z => h z / ‖z‖^2,hw,fun _ h => (hd h).1,?_⟩⟩
  intro z h₁ h₂
  obtain ⟨_,hh',⟨he',hi⟩,hp,hn'⟩ := hd h₂
  have hq := pow_ne_zero 2 (norm_ne_zero_iff.mpr h₁)
  refine ⟨hh'.continuousAt.div (continuousAt_id.norm.pow _) hq,?_,
    smul_ne_zero hq (mt hi h₁),hp,hn'⟩
  rw [he',show W z = ‖z‖^2 • G z from rfl,smul_smul,div_mul_cancel₀ _ hq]

def Model.side {Y : ℂ → ℂ} (N : Model Y) (ha : AnalyticAt ℝ Y 0)
    (hi : ∀ z, z ≠ 0 → ‖z‖ < r → N.F z ≠ 0)
    {S : Set ℂ} {v : ℝ → ℂ} (hv : ContinuousOn v (Ici 0))
    (hu : ∀ r, 0 ≤ r → ‖v r‖ = 1)
    (he : ∀ z ∈ closure S, z ≠ 0 → ‖z‖ < r → ¬ On (v ‖z‖) z) : Side N.flow S r :=
  ⟨N.back,N.F,N.reverses,N.complete,N.solves,N.lip,ha.congr N.eq.symm,hi,v,hv,hu,he⟩

theorem same_sign {c : ℂ → ℝ} {S : Set ℂ} (hs : IsPreconnected S)
    (hc : ContinuousOn c S) (hn : ∀ z ∈ S, c z ≠ 0) :
    (∀ z ∈ S, c z < 0) ∨ (∀ z ∈ S, 0 < c z) := by
  by_contra! h
  obtain ⟨⟨x,hx,h₁⟩,y,hy,h₂⟩ := h
  obtain ⟨z,hz,he⟩ := hs.intermediate_value hy hx hc ⟨h₂,h₁⟩
  exact hn z hz he


namespace Reduction
variable (D : Reduction X R) {S : Set ℂ}

def Oriented (S : Set ℂ) (b : Evolution ℂ) : Prop :=
  ((∀ z ∈ S, D.c z < 0) ∧ b = D.pos.flow) ∨
  ((∀ z ∈ S, 0 < D.c z) ∧ b = D.neg.flow)

theorem piece (hr : r ≤ R) (ho : IsOpen S) (hs : IsPreconnected S)
    (hm : ∀ z ∈ S, ‖z‖ ∈ Ioo 0 r ∧ X z ≠ 0)
    {v : ℝ → ℂ} (hv : ContinuousOn v (Ici 0))
    (hu : ∀ r, 0 ≤ r → ‖v r‖ = 1)
    (he : ∀ z ∈ closure S, z ≠ 0 → ‖z‖ < r → ¬ On (v ‖z‖) z) :
    ∃ P : Piece D.M.F r, P.S = S ∧ D.Oriented S P.b := by
  have hd (z : ℂ) (hz : z ∈ S) := D.data z (norm_pos_iff.mp (hm z hz).1.1)
    ((hm z hz).1.2.trans_le hr)
  have hc : ContinuousOn D.c S := fun z hz => (hd z hz).1.continuousWithinAt
  have hn (z : ℂ) (hz : z ∈ S) : D.c z ≠ 0 := by
    intro h
    exact (hm z hz).2 (by rw [(hd z hz).2.1,h,zero_smul])
  rcases same_sign hs hc hn with h|h
  · have hi (z : ℂ) (hz : z ≠ 0) (hb : ‖z‖ < r) : D.pos.F z ≠ 0 := by
      obtain ⟨_,_,h₁,h₂,_⟩ := D.data z hz (hb.trans_le hr)
      exact h₂.trans_ne h₁
    refine ⟨⟨S,D.pos.flow,D.pos.side D.analytic hi hv hu he,-D.c,hc.neg,
      fun z hz => neg_pos.mpr (h z hz),?_,ho⟩,rfl,.inl ⟨h,rfl⟩⟩
    intro z hz
    change D.M.F z = -((-D.c z) • D.pos.F z)
    rw [D.eq _ ((hm z hz).1.2.trans_le hr),(hd z hz).2.1,(hd z hz).2.2.2.1,neg_smul,neg_neg]
  · have hi (z : ℂ) (hz : z ≠ 0) (hb : ‖z‖ < r) : D.neg.F z ≠ 0 := by
      obtain ⟨_,_,h₁,_,h₂⟩ := D.data z hz (hb.trans_le hr)
      exact h₂.trans_ne (neg_ne_zero.mpr h₁)
    refine ⟨⟨S,D.neg.flow,D.neg.side D.analytic.neg hi hv hu he,D.c,hc,h,?_,ho⟩,
      rfl,.inr ⟨h,rfl⟩⟩
    intro z hz
    change D.M.F z = -(D.c z • D.neg.F z)
    rw [D.eq _ ((hm z hz).1.2.trans_le hr),(hd z hz).2.1,(hd z hz).2.2.2.2,smul_neg,neg_neg]

theorem unique {b d : Evolution ℂ} (h : S.Nonempty)
    (hb : D.Oriented S b) (hd : D.Oriented S d) : b = d := by
  obtain ⟨z,hz⟩ := h
  rcases hb with ⟨h₁,rfl⟩|⟨h₁,rfl⟩ <;> rcases hd with ⟨h₂,rfl⟩|⟨h₂,rfl⟩
  · rfl
  · exact ((h₁ z hz).not_ge (h₂ z hz).le).elim
  · exact ((h₂ z hz).not_ge (h₁ z hz).le).elim
  · rfl

end Reduction
end Plane.Sector
