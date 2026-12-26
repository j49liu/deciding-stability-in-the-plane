import Plane.LocalDirection

/-! # The outgoing-direction criterion for the original locally Lipschitz field -/

namespace Plane.Transverse
open Evolution LocalFlow

variable {f b : Evolution ℂ} {F : ℂ → ℂ}

theorem first_backward (hc : Continuous F) (hd : b.Solves F)
    (hr : f.Reverses b) (hu : ¬ f.LS) {R : ℝ} (hR : 0 < R)
    (hz : ∀ z, z ≠ 0 → ‖z‖ ≤ R → F z ≠ 0)
    (ha : ∀ z, z ≠ 0 → b.Trapped z R → ¬ b.Returns z) :
    ∃ y, y ≠ 0 ∧ b.Trapped y R ∧ b.Attracted y := by
  obtain ⟨ε,hε,h⟩ := hr.trapped_of_unstable hu
  obtain ⟨x,hx,hx'⟩ := h _ (lt_min hε hR) (min_le_left _ _)
  exact connection hc hd hr (norm_pos_iff.mp ((lt_min hε hR).trans_eq hx.symm))
    (fun t ht => ⟨(hx' t ht).1,(hx' t ht).2.trans (min_le_right _ _)⟩) hz ha

theorem local_attraction (hl : LocallyLipschitz F) (hz : F 0 = 0)
    (ha : AnalyticAt ℝ F 0)
    (ht : ∃ δ : ℝ, 0 < δ ∧ ∀ x, ‖x‖ < δ → (evolution_lip hl hz).Attracted x) :
    let b := evolution_lip (F := -F) hl.neg (by simp [hz])
    (ODE.LS F ↔ ∀ x, x ≠ 0 → b.Attracted x → ¬ b.HasDirection x) ∧
      (ODE.LAS F ↔ ODE.LS F) := by
  let f := evolution_lip hl hz
  let b := evolution_lip (F := -F) hl.neg (by simp [hz])
  have hr : f.Reverses b := reverses_lip hl hz
  have hd : b.Solves (-F) := evolution_solves_lip hl.neg _
  dsimp only
  rw [← (realizes_lip hl hz).ls,← (realizes_lip hl hz).las]
  refine ⟨⟨fun hs x hx he _ => hr.unstable_of_backward_attraction hx he hs,?_⟩,
    ⟨And.left,fun hs => ⟨hs,ht⟩⟩⟩
  intro h
  by_contra hu
  obtain ⟨δ,hδ,ht⟩ := ht
  have hy (z : ℂ) (h : ‖z‖ ≤ δ/2) : f.Attracted z :=
    ht z (h.trans_lt (half_lt_self hδ))
  have hn (z : ℂ) (hx : z ≠ 0) (hm : ‖z‖ ≤ δ/2) : (-F) z ≠ 0 := by
    apply neg_ne_zero.mpr
    intro he
    have hγ : Arc F z 1 (fun _ => z) :=
      ⟨rfl,fun u _ => by rw [he]; exact hasDerivAt_const u _⟩
    have hp : f.Returns z := ⟨1,one_pos,⟨_,hγ⟩,hγ.value hl⟩
    exact hp.not_attracted hx (hy z hm)
  have hb (z : ℂ) (hx : z ≠ 0) (ht : b.Trapped z (δ/2)) : ¬ b.Returns z := by
    have hm := (ht 0 le_rfl).2
    rw [b.start] at hm
    exact fun hp => ((hr.returns_iff z).mpr hp).not_attracted hx (hy z hm)
  obtain ⟨x,hx,hm,he⟩ := first_backward hl.neg.continuous hd hr hu (half_pos hδ) hn hb
  have h0 := (hm 0 le_rfl).2
  rw [b.start] at h0
  exact h x hx he (direction hr hd ha.neg hx (hy x h0) he)

end Plane.Transverse
