import Plane.AngularGlobal
import Plane.Search

/-! # Deciding global stability with supplied inner and outer radii -/

noncomputable section
namespace Plane.Angular
open Real Set Scalar Numeric Euler Euler.Net Probe Return
open Probe.Exit (Ratio number known_number)

def sample (a b : ℝ) (x : Pt) := a + (b-a)*((x 0+1)/2)

theorem interval_sample {a b : ℝ} (hab : a < b) {x : Pt} (hx : ‖x‖ ≤ 1) :
    sample a b x ∈ Icc a b := by
  have h := abs_le.mp ((le_max_left ..).trans (show max |x 0| |x 1| ≤ 1 by rwa [← norm_point]))
  unfold sample
  constructor <;> nlinarith

theorem sample_onto {a b r : ℝ} (hab : a < b) (hr : r ∈ Icc a b) :
    ∃ x : Pt, ‖x‖ ≤ 1 ∧ sample a b x = r := by
  let u := 2*(r-a)/(b-a)
  have hp : 0 < b-a := sub_pos.mpr hab
  have hu : 0 ≤ u := div_nonneg (by linarith [hr.1]) hp.le
  have hu' : u ≤ 2 := (div_le_iff₀ hp).mpr (by linarith [hr.2])
  refine ⟨![u-1,0],?_,?_⟩
  · simp only [norm_point,Matrix.cons_val_zero,Matrix.cons_val_one,abs_zero,max_le_iff]
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,zero_le_one⟩
  · simp only [sample,Matrix.cons_val_zero,sub_add_cancel,u]
    field_simp
    ring

structure Radii (f : Evolution ℂ) (a b : ℝ) : Prop where
  positive : 0 < a
  ordered : a < b
  basin : ∀ z, ‖z‖ ≤ a → f.Attracted z
  outer : ∀ z, z ≠ 0 → f.Returns z → ‖z‖ ≤ b

theorem annulus {f : Evolution ℂ} (h : Complete f) (hs : f.LS) (hb : Bounded f)
    {a b : ℝ} (hr : Radii f a b) :
    (∀ x, ‖x‖ ≤ 1 → (f.run (sample a b x) (2*π)).re ≠ sample a b x) ↔ f.GAS := by
  rw [h.gas_iff hs hb,h.count]
  constructor
  · rintro hn ⟨r,_,hu⟩
    obtain ⟨hp,he⟩ := hu 0
    have ht := (h.ray_returns hp).mpr he
    have hz := Complex.ofReal_ne_zero.mpr hp.ne'
    have h₁ : ‖(r 0:ℂ)‖ = r 0 := by rw [Complex.norm_real,Real.norm_of_nonneg hp.le]
    have h₂ : a ≤ r 0 := le_of_not_gt (fun h =>
      ht.not_attracted hz (hr.basin _ (h₁.trans_le h.le)))
    obtain ⟨x,hx,hx'⟩ := sample_onto hr.ordered ⟨h₂,h₁.symm.trans_le (hr.outer _ hz ht)⟩
    exact hn _ hx (by rw [hx',h.next hp,he,Complex.ofReal_re])
  · intro hn x hx he
    have hp := hr.positive.trans_le (interval_sample hr.ordered hx).1
    rw [h.next hp,Complex.ofReal_re] at he
    exact hn ⟨fun _ => sample a b x,fun _ _ _ => Subsingleton.elim ..,fun _ => ⟨hp,he⟩⟩

variable {D : ℕ → Prop} {f b : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}

theorem complete_of_bounded (s : System (fun e _ => D e) f F)
    (ha : ∀ e, D e → Spiral.Angular (pointField (F e)))
    (hr : ∀ e, D e → (f e).Reverses (b e)) (hb : ∀ e, D e → Bounded (f e)) :
    ∀ e, D e → Complete (f e) := by
  obtain ⟨_,_,_,h⟩ := s
  refine fun e he => ⟨⟨_,ha e he,(h e 0 he).2⟩,⟨_,hr e he⟩,fun z => ?_⟩
  obtain ⟨R,hR⟩ := hb e he z
  exact (f e).continuation z R hR

theorem failure_re (s : System (fun e _ => D e) f F)
    (ha : ∀ e, D e → Spiral.Angular (pointField (F e)))
    (hr : ∀ e, D e → (f e).Reverses (b e)) (hb : ∀ e, D e → Bounded (f e))
    (hs : ∀ e, D e → (f e).LS) (hh : ∀ e, D e → AllHyper (f e)) :
    ∃ A : ℕ → Prop, REPred A ∧ ∀ e, D e → (A e ↔ ¬(f e).GAS) := by
  have hc := complete_of_bounded s ha hr hb
  obtain ⟨W,hW,h⟩ := count_enumerable s ha hc hh
  refine ⟨fun e => W e 1,Partrec.comp hW (Computable.id.pair (.const 1)),fun e he => ?_⟩
  simp only [h e he,(hc e he).gas_iff (hs e he) (hb e he),not_not]

theorem decides (s : System (fun e _ => D e) f F)
    (ha : ∀ e, D e → Spiral.Angular (pointField (F e)))
    (hr : ∀ e, D e → (f e).Reverses (b e)) (hb : ∀ e, D e → Bounded (f e))
    (hs : ∀ e, D e → (f e).LS) (hh : ∀ e, D e → AllHyper (f e))
    {p q : ℕ → Ratio} (hp : Primrec p) (hq : Primrec q)
    (hd : ∀ e, D e → Radii (f e) (number (p e)) (number (q e))) :
    Search.DecidesOn D (fun e => (f e).GAS) := by
  have hc := complete_of_bounded s ha hr hb
  obtain ⟨Y,hY,hy⟩ := failure_re s ha hr hb hs hh
  have hu : System (UnitDomain D) f F := s.weaken (fun _ _ h => h.1)
  let r (e : ℕ) := sample (number (p e)) (number (q e))
  have ht : Known (UnitDomain D) r := by
    have h₁ := known_number (D := UnitDomain D) hp
    have h₂ := known_number (D := UnitDomain D) hq
    have h₃ : Known (UnitDomain D) (fun _ x => (x 0+1)/2) := by
      refine (((Known.coord 0).add Known.one).mul (Known.num (rat 1 2))).eq ?_
      intro e x
      simp
      ring
    exact h₁.add ((h₂.sub h₁).mul h₃)
  have hz : K (UnitDomain D) (fun e x => (r e x:ℂ)) := ⟨ht,Known.zero⟩
  obtain ⟨hl,hk⟩ := hu.run hz known_turn (fun _ _ _ => two_pi_pos.le)
  obtain ⟨X,hX,hx⟩ := (hl.guard (hk.1.ne (ht.weaken fun _ _ h => h.1))).compact
  refine Search.race hX hY (fun e he => ⟨(hx _ he).trans ?_,hy e he⟩)
  rw [← annulus (hc e he) (hs e he) (hb e he) (hd e he)]
  simp only [r,(hc e he).live _ _ two_pi_pos.le,true_and]

end Plane.Angular
