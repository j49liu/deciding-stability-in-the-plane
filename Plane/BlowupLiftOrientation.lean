import Plane.BlowupLiftRegular
import Plane.BlowupJetChain

/-! # Both time orientations of a centered blow-up -/
noncomputable section
namespace Plane.BlowupLift
open Filter Topology Set Euler.Net AlgebraicSeries
open BlowupJet (sign sign_ne orientation)
open Escape (coords)

def Reaches (F : ℂ → ℂ) (p : Chart) (b : Bool) :=
  ∃ z, Arc F z (fun _ => 1) ∧ p.Meets z ∧
    ∀ᶠ t in atTop, 0 < sign b * (p.lift (z t)).re

variable {z : ℝ → ℂ} {F G : ℂ → ℂ} {p : Chart} {b : Bool} {m : ℕ} {a : ℝ → ℝ}

theorem oriented_speed {w : ℂ} (h : 0 < sign b * w.re) (p : Chart) (m : ℕ) :
    0 < orientation p.swap b m * (p.det w / w.re^m) := by
  have he := BlowupJet.orientation_pos (z := coords w) (s := p.swap) (b := b)
    (c := p.center) h m
  rwa [BlowupJet.jac_det,show sign p.swap * coords w 0 = p.det w by
    unfold Chart.det sign; split <;> simp] at he

theorem Arc.scaled (h : Arc F z a) {r : ℝ} (hr : r ≠ 0) :
    Arc (r • F) z (fun t => a t / r) := by
  refine ⟨analyticAt_const.smul h.analytic,h.limit,?_⟩
  filter_upwards [h.regular] with t ht
  refine ⟨ht.1,div_ne_zero ht.2.1 hr,ht.2.2.1.div continuousAt_const hr,?_⟩
  rw [Pi.smul_apply,← mul_smul,div_mul_cancel₀ _ hr]
  exact ht.2.2.2

theorem Arc.unscaled {r : ℝ} (hr : r ≠ 0) (hF : AnalyticAt ℝ F 0)
    (h : Arc (r • F) z a) : Arc F z (fun t => a t * r) := by
  refine ⟨hF,h.limit,?_⟩
  filter_upwards [h.regular] with t ht
  refine ⟨ht.1,mul_ne_zero ht.2.1 hr,ht.2.2.1.mul continuousAt_const,?_⟩
  rw [mul_smul]
  exact ht.2.2.2

theorem reaches_iff (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hd : Divided p m F G) (hg : AnalyticAt ℝ G 0) :
    Reaches F p b ↔ Arrives (orientation p.swap b m • G) (sign b) := by
  have ho : orientation p.swap b m ≠ 0 :=
    mul_ne_zero (sign_ne _) (pow_ne_zero _ (sign_ne _))
  constructor
  · rintro ⟨z,h,hp,hb⟩
    refine ⟨_,_,(h.divide hp hd hg).scaled ho,?_⟩
    filter_upwards [hb] with t ht
    refine ⟨?_,ht⟩
    have he := inv_pos.mpr (oriented_speed ht p m)
    simpa [dividedWeight,Chart.weight,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using he
  rintro ⟨q,a,h,hb⟩
  have hn : ∀ᶠ t in atTop, (q t).re ≠ 0 :=
    hb.mono fun _ h => right_ne_zero_of_mul h.2.ne'
  have hu := (h.unscaled ho hg).project hF hd hn
  have hp : ∀ᶠ t in atTop, 0 < projectWeight p m q (fun t => a t * orientation p.swap b m) t := by
    filter_upwards [hb] with t ht
    simpa [projectWeight,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
      mul_pos ht.1 (oriented_speed ht.2 p m)
  obtain ⟨S,hs,he⟩ := hu.retime hz hp
  have hq : (p.lift ∘ p.project ∘ q ∘ S) =ᶠ[atTop] q ∘ S :=
    (hs.eventually hn).mono fun _ h => p.lift_project h
  refine ⟨_,he,⟨?_,(h.limit.comp hs).congr' hq.symm⟩,?_⟩
  · filter_upwards [hs.eventually hn] with t ht
    simpa only [Function.comp_apply,p.lift_project ht]
  filter_upwards [hs.eventually hb] with t ht
  simpa only [Function.comp_apply,p.lift_project (right_ne_zero_of_mul ht.2.ne')] using ht.2

theorem Reaches.characteristic (h : Reaches F p b) (hz : F 0 = 0) : Characteristic F := by
  obtain ⟨z,h,hp,_⟩ := h
  exact h.characteristic (h.directed_of_meets hp) hz (Eventually.of_forall fun _ => one_pos)

theorem characteristic_reaches (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) :
    Characteristic F ↔ ∃ p b, Reaches F p b := by
  constructor
  · rintro ⟨z,w,hw,ht,hd,hr⟩
    have h : Arc F z (fun _ => 1) := by
      refine ⟨hF,ht,?_⟩
      filter_upwards [hr] with t ht
      exact ⟨ht.1,one_ne_zero,continuousAt_const,by simpa only [one_smul] using ht.2⟩
    obtain ⟨p,hp⟩ := h.meets ⟨w,hw,hd⟩
    rcases strict (h.transform hp).cont_re hp.1 with hh|hh
    · exact ⟨p,false,z,h,hp,by simpa [sign] using hh⟩
    exact ⟨p,true,z,h,hp,by simpa [sign] using hh⟩
  rintro ⟨p,b,h⟩
  exact h.characteristic hz

end Plane.BlowupLift
