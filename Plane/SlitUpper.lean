import Plane.SlitDetect
import Plane.GerkoConsequences

/-! # Computing return signs and the two predictions from one field oracle -/
noncomputable section
namespace Plane.Slit
open Filter Topology Set Euler Euler.Net Scalar Numeric Probe Return Return.Predictor

structure Ray (f : Evolution ℂ) (F : ℂ → ℂ) (v : ℂ) (P : ℝ → ℝ) (a : ℝ)
    extends Section f P a where
  shape : ray = pt v
  hits : ∀ r ∈ Ioo 0 a, Data f F v r (time r) (P r)

theorem Ray.first_return {f : Evolution ℂ} {F : ℂ → ℂ} {v : ℂ} {P : ℝ → ℝ} {a : ℝ}
    (S : Ray f F v P a) : S.toSection.First := by
  intro r hr t ht w hw
  simp only [S.shape]
  exact (S.hits r hr).first _ ht _ hw

def Ray.analyticSection {f : Evolution ℂ} {F : ℂ → ℂ} {v : ℂ} {P : ℝ → ℝ} {a : ℝ}
    (S : Ray f F v P a) (hd : f.Solves F) (ha : AnalyticOnNhd ℝ P (Ioo 0 a)) :
    AnalyticSection f P a where
  toSection := S.toSection
  analytic := ha
  no_earlier := S.first_return
  projection := projection S.toSection hd S.shape S.hits
  through_zero := by rw [S.shape]; simp [pt]
  ray_cont := by rw [S.shape]; unfold pt; fun_prop

variable {D : ℕ → Prop} {f : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}
  {v : ℕ → ℂ} {a : ℕ → ℝ} {P : ℕ → ℝ → ℝ}

structure Input (D : ℕ → Prop) (f : ℕ → Evolution ℂ) (F : ℕ → ℂ → ℂ)
    (v : ℕ → ℂ) (a : ℕ → ℝ) (P : ℕ → ℝ → ℝ) where
  field : System (fun e _ => D e) f F
  direction : K (UnitDomain D) (fun e _ => v e)
  radius : Known (UnitDomain D) (fun e _ => a e)
  rays : ∀ e, D e → Ray (f e) (F e) (v e) (P e) (a e)

theorem Input.signs (h : Input D f F v a P) (b : Bool) :
    ∃ A, Enumerable A ∧ ∀ e, D e → ∀ j,
      A e j ↔ compareAt b (sample (a e) j) (P e (sample (a e) j)) := by
  let d := UnitDomain (fun p : ℕ × ℕ => D p.1)
  have hk : Known d (fun p _ => sample (a p.1) p.2) := by
    have hp : Primrec (fun p : ℕ × ℕ => rat 1 (p.2+2)) :=
      rat_pr.comp (.const 1) (Primrec.succ.comp (Primrec.succ.comp .snd))
    refine ((h.radius.precomp (Primrec.fst (α := ℕ) (β := ℕ))).mul (Known.const hp)).eq ?_
    intro p x
    simp [sample,div_eq_mul_inv]
  have hs := (h.field.weaken (D' := UnitDomain D) (fun _ _ hh => hh.1)).precomp
    (Primrec.fst (α := ℕ) (β := ℕ))
  obtain ⟨A,hA,he⟩ := search (d := fun p : ℕ × ℕ => D p.1) hs
    (h.direction.precomp .fst) hk b
  refine ⟨fun e j => A (e,j),hA,fun e hd j => ?_⟩
  have sr := h.rays e hd
  exact he (e,j) hd _ _ (sr.hits _ (sample_interval sr.germ.radius j))
    (h.field.continuous e hd) (h.field.solves e hd)

theorem Input.local_predictions (h : Input D f F v a P)
    (ha : ∀ e, D e → AnalyticOnNhd ℝ (P e) (Ioo 0 (a e)))
    (hf : ∀ e, D e → NoSmallIsolated (f e)) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
      ∀ᶠ n in atTop, Correct (f e).LS (f e).LAS (G e n) := by
  obtain ⟨L,hL,hl⟩ := h.signs false
  obtain ⟨R,hR,hr⟩ := h.signs true
  exact Predictor.local_predictions f D P a (fun e he =>
    (h.rays e he).analyticSection (h.field.solves e he) (ha e he)) hf hL hR hl hr

open Evolution.PolynomialChart in
theorem Input.polynomial {d B : ℕ} {C : ℕ → ℕ → ℕ → ℂ}
    (h : Input D (fun e => original d (C e)) (fun e => raw d (C e)) v a P)
    (hp : DegreePrediction d B) (ha : ∀ e, D e → AnalyticOnNhd ℝ (P e) (Ioo 0 (a e))) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
      (∀ᶠ n in atTop, Correct (original d (C e)).LS (original d (C e)).LAS (G e n)) ∧
      (Changes (G e)).Finite ∧ (Changes (G e)).ncard ≤ 1 + B := by
  obtain ⟨L,hL,hl⟩ := h.signs false
  obtain ⟨R,hR,hr⟩ := h.signs true
  exact hp C D P a (fun e he => (h.rays e he).analyticSection
    (h.field.solves e he) (ha e he)) L R hL hR hl hr

end Plane.Slit
