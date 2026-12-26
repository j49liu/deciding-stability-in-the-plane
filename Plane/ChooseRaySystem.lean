import Plane.ChooseRayTurn
import Plane.ProbeSystem
import Plane.ProbeEither

/-! # The point oracle after a computable change of orientation -/
noncomputable section
namespace Plane.ChooseRay
open Euler Euler.Net Probe Scalar Numeric
open Escape (coords)

private def m (x : Pt) := coords (mirror false (coords.symm x))

private theorem mirror_re (z : ℂ) : (mirror false z).re = z.re := rfl

private theorem m_norm (x : Pt) : ‖m x‖ = ‖x‖ := by
  rw [norm_point,norm_point]
  simp [m,orient,mirror_re]

private theorem m_dist (x y : Pt) : ‖m x - m y‖ = ‖x - y‖ := by
  simpa only [m,map_sub] using m_norm (x-y)

private theorem changed (F : ℂ → ℂ) (x : Pt) :
    pointField (field false F) x = m (pointField F (m x)) := by
  simp [field,m,pointField]

private def flip (i : ℕ) := Encodable.encode ((unpack i).1,negQ (unpack i).2)

private theorem flip_pr : Primrec flip :=
  Primrec.encode.comp ((Primrec.fst.comp unpack_pr).pair
    (negQ_pr.comp (Primrec.snd.comp unpack_pr)))

private theorem flip_pt (i : ℕ) : pt (flip i) = m (pt i) := by
  funext k
  fin_cases k <;> simp only [Fin.zero_eta,Fin.mk_one,pt_zero,pt_one,flip,m,unpack_encode,
    neg_val,coord_re,coord_im,mirror_im,mirror_re,coord_re',coord_im']
  rfl

private def flipped (o : Oracle) : Oracle where
  bound := o.bound
  bound_re := o.bound_re
  value e d i j := ∃ k, o.value e d (flip i) k ∧ flip k = j
  value_re := by
    apply enum_exists
    have hx := Primrec.fst (α := ℕ × ℕ × ℕ × ℕ) (β := ℕ)
    have hy := Primrec.snd.comp hx
    have hz := Primrec.snd.comp hy
    have h := (Primrec.fst.comp hx).pair
      ((Primrec.fst.comp hy).pair ((flip_pr.comp (Primrec.fst.comp hz)).pair .snd))
    have h₁ := Euler.pre o.value_re h
    exact both h₁ (Primrec.eq.comp (flip_pr.comp .snd) (Primrec.snd.comp hz)).computablePred.to_re

private theorem accurate {F : ℂ → ℂ} {o : Oracle} {e : ℕ} (h : Accurate o e (pointField F)) :
    Accurate (flipped o) e (pointField (field false F)) := by
  refine ⟨h.get,fun R M hb => ?_,fun d hd i => ?_,?_⟩
  · have hr := h.bounds R M hb
    constructor
    · intro x hx
      rw [changed,m_norm]
      exact hr.speed _ ((m_norm _).trans_le hx)
    intro x y hx hy
    rw [changed,changed,m_dist,← m_dist x y]
    exact hr.lip _ _ ((m_norm _).trans_le hx) ((m_norm _).trans_le hy)
  · obtain ⟨k,hk⟩ := h.next d hd (flip i)
    exact ⟨_,k,hk,rfl⟩
  · rintro d hd i j ⟨k,hk,rfl⟩
    rw [flip_pt,changed,m_dist,← flip_pt]
    exact h.approx d hd (flip i) k hk

private def merge (o : Oracle) {E : ℕ → ℕ} (he : Primrec E)
    {A B : ℕ → Prop} (ha : REPred A) (hb : REPred B) : Oracle where
  bound i := o.bound (E i)
  bound_re := by
    have h := (he.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ))).pair .snd
    exact Euler.pre (P := fun z : ℕ × ℕ × ℕ => o.bound z.1 z.2.1 z.2.2) o.bound_re h
  value i d x y := (A i ∧ o.value (E i) d x y) ∨ (B i ∧ (flipped o).value (E i) d x y)
  value_re := by
    have h := (he.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ × ℕ))).pair .snd
    have hv (u : Oracle) := Euler.pre (P := fun z : ℕ × ℕ × ℕ × ℕ =>
      u.value z.1 z.2.1 z.2.2.1 z.2.2.2) u.value_re h
    have hi := Primrec.fst (α := ℕ) (β := ℕ × ℕ × ℕ)
    exact either (both (Euler.pre ha hi) (hv o)) (both (Euler.pre hb hi) (hv (flipped o)))

private theorem merge_ok {o : Oracle} {E : ℕ → ℕ} (he : Primrec E)
    {A B : ℕ → Prop} (ha : REPred A) (hb : REPred B)
    {i : ℕ} {F : ℂ → ℂ} {s : Bool} (h : Accurate o (E i) (pointField F))
    (hs : (A i ↔ s = true) ∧ (B i ↔ s = false)) :
    Accurate (merge o he ha hb) i (pointField (field s F)) := by
  cases s
  · have h' := accurate h
    refine ⟨h'.get,h'.bounds,fun d hd j => ?_,fun d hd j k hk => ?_⟩
    · obtain ⟨k,hk⟩ := h'.next d hd j
      exact ⟨k,.inr ⟨hs.2.mpr rfl,hk⟩⟩
    rcases hk with h₁|h₂
    · cases hs.1.mp h₁.1
    · exact h'.approx _ hd _ _ h₂.2
  · refine ⟨h.get,h.bounds,fun d hd j => ?_,fun d hd j k hk => ?_⟩
    · obtain ⟨k,hk⟩ := h.next d hd j
      exact ⟨k,.inl ⟨hs.1.mpr rfl,hk⟩⟩
    rcases hk with h₁|h₂
    · exact h.approx _ hd _ _ h₁.2
    · cases hs.2.mp h₂.1

theorem system {D : ℕ → Prop} {s : ℕ → Bool} {f : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}
    (h : ∃ A B, REPred A ∧ REPred B ∧ ∀ e, D e → (A e ↔ s e = true) ∧ (B e ↔ s e = false))
    (S : System (fun e _ => D e) f F) :
    System (fun e _ => D e) (fun e => turn (s e) (f e)) (fun e => field (s e) (F e)) := by
  obtain ⟨A,B,ha,hb,h⟩ := h
  obtain ⟨o,E,he,H⟩ := S
  exact ⟨merge o he ha hb,id,Primrec.id,fun i x hi =>
    ⟨merge_ok he ha hb (H i x hi).1 (h i hi),turn_solves _ (H i x hi).2⟩⟩

end Plane.ChooseRay
