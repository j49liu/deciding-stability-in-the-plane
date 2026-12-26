import Plane.TaylorAskRule
import Plane.TaylorSign

/-! # Testing Taylor sign conditions on the punctured zero set -/
noncomputable section
namespace Plane.Resolve.Arm.Ask.Taylor
open Euler Euler.Net AlgebraicSeries BlowupJet Filter Topology
open Foliate.TaylorSign (Represents Check check_semi check_iff)
open Foliate.TaylorTip (Marker marker_semi marker_iff)
open Jump (Semi)

def endpoint (z : Bool) (p : Code) :=
  (z = false ∧ Clear p.1.1) ∨ p.1.2 = some false ∧
    ∃ u : Fin 2 × ℕ, Marker p.1.1 u.1 u.2 ∧ Check z p.1.1 p.2 u.1 u.2

def ask (z : Bool) := result z (endpoint z)

theorem endpoint_semi (z : Bool) : Semi (endpoint z) := by
  unfold endpoint
  apply Semi.either (Semi.of_re (both (Primrec.eq.comp (.const z) (.const false)).computablePred.to_re
    (Euler.pre clear_re (Primrec.fst.comp .fst))))
  apply Semi.both (Semi.of_re (Primrec.eq.comp (Primrec.snd.comp .fst)
    (.const (some false))).computablePred.to_re)
  apply Semi.some
  have hp := Primrec.fst (α := Code) (β := Fin 2 × ℕ)
  have he := Primrec.fst.comp (Primrec.fst.comp hp)
  have hq := Primrec.snd.comp hp
  exact (marker_semi.pre (he.pair .snd)).both ((check_semi z).pre (he.pair (hq.pair .snd)))

theorem ask_semi (z : Bool) : Semi (ask z) :=
  result_semi z (endpoint_semi z)

theorem endpoint_correct (z : Bool) : Correct z (endpoint z) := by
  intro p A F P Q h
  have hz : Clear p.1 ↔ F 0 ≠ 0 := by
    rw [Clear,query_nonzero h.coef,h.exp.center]
  constructor
  · rintro (⟨rfl,hy⟩|⟨he,⟨i,m⟩,hm,hq⟩)
    · have hn := hz.mp hy
      exact ⟨.inl hn,by simp [miss_clear (a := p.2) (P := P) h.exp hn]⟩
    obtain ⟨hi,ψ,hψ⟩ := (marker_iff h.coef h.exp i m).mp hm
    refine ⟨.inr ⟨he,m,ψ,hψ⟩,?_⟩
    change p.2 = some false at he
    rw [he,miss_graph h.exp hψ]
    exact (check_iff h.coef h.exp hi hψ h.test z).mp hq
  rintro ⟨hd,ha⟩
  rcases hd with hn|⟨he,m,ψ,hψ⟩
  · have hf : z = false := by
      cases z
      · rfl
      exact (ha.mp rfl (miss_clear h.exp hn)).elim
    exact .inl ⟨hf,hz.mpr hn⟩
  obtain ⟨i,hi⟩ : ∃ i, A (0,m) i ≠ 0 := by
    by_contra! hh
    exact hψ.regular (funext hh)
  rw [he,miss_graph h.exp hψ] at ha
  exact .inr ⟨he,(i,m),(marker_iff h.coef h.exp i m).mpr ⟨hi,ψ,hψ⟩,
    (check_iff h.coef h.exp hi hψ h.test z).mpr ha⟩

theorem ask_iff {e A F Q P} (he : Coefficients machine e A) (hf : Expansion A F)
    (hn : A ≠ 0) (hq : Represents Q P) (z : Bool) :
    ask z (e,Q) ↔ (z = true ↔ ∃ᶠ x in 𝓝[≠] (0:Pt), F x = 0 ∧ P x) :=
  result_iff (endpoint_correct z) he hf hn hq

end Plane.Resolve.Arm.Ask.Taylor
