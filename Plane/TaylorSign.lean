import Plane.TaylorSignAxis
import Plane.TaylorSignPull
import Plane.TaylorSignSemi

/-! # Testing a finite conjunction on the two halves of a marked analytic graph -/

noncomputable section
namespace Plane.Foliate.TaylorSign
open Euler.Net Filter Topology AlgebraicSeries
open BlowupJet (machine sign)
open Resolve (Jet Expansion)

variable {h m : ℕ} {i : Fin 2} {B : Jet} {H : Pt → Pt} {ψ : ℝ → ℝ}
  {q : Query} {P : Pt → Prop}

private theorem mark_atom (hh : Coefficients machine h B) (hb : Expansion B H)
    (hi : B (0,m) i ≠ 0) (hm : Resolve.Mark B H m ψ) {e : ℕ} {f : Pt → ℝ}
    (he : TaylorAlg.Named e f) (s b : Bool) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), (Atom (TaylorShear.recode e h i m) s b ↔
      if b then 0 < f ![sign s * x,ψ (sign s * x)] else f ![sign s * x,ψ (sign s * x)] = 0) := by
  obtain ⟨A,F,ha,hf,hz⟩ := he
  have hs : TaylorShear.Solves H i m ψ := hm.vanish i (m-1) (by have := hm.pos; omega)
  obtain ⟨J,hj⟩ := BlowupLift.Taylor.of_analytic (sheared_analytic hf.analytic hm.analytic hm.zero)
  have hc := TaylorShear.coefficients ha hf hh hb hm.pos hi hm.analytic hm.zero hs hj
  have ht := (Resolve.graph_near hm.analytic hm.zero).comp (scale_near s)
  filter_upwards [axis_atom hc hj s b,ht.eventually hz] with x hx hy
  simp only [Function.comp_apply] at hy
  simpa [sheared,shear,hy] using hx

private theorem mark_list (hh : Coefficients machine h B) (hb : Expansion B H)
    (hi : B (0,m) i ≠ 0) (hm : Resolve.Mark B H m ψ) {fs : List ((Pt → ℝ) × Bool)}
    (hr : List.Forall₂ (fun a b => TaylorAlg.Named a.1 b.1 ∧ a.2 = b.2) q fs) (s : Bool) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), (Side h q i m s ↔ ∀ t ∈ fs,
      if t.2 then 0 < t.1 ![sign s * x,ψ (sign s * x)] else t.1 ![sign s * x,ψ (sign s * x)] = 0) := by
  unfold Side
  induction hr with
  | nil => simp
  | @cons a b q fs ht _ ih =>
    filter_upwards [mark_atom hh hb hi hm ht.1 s b.2,ih] with x hx hh'
    simp only [List.forall_mem_cons,ht.2]
    exact and_congr hx hh'

private theorem side_iff (hh : Coefficients machine h B) (hb : Expansion B H)
    (hi : B (0,m) i ≠ 0) (hm : Resolve.Mark B H m ψ) (hp : Represents q P) (s : Bool) :
    Side h q i m s ↔ ∃ᶠ x in 𝓝[>] (0:ℝ), P ![sign s * x,ψ (sign s * x)] := by
  obtain ⟨fs,hr,he⟩ := hp
  have ht := (Resolve.graph_near hm.analytic hm.zero).comp (scale_near s)
  have ha : ∀ᶠ x in 𝓝[>] (0:ℝ), (Side h q i m s ↔ P ![sign s * x,ψ (sign s * x)]) := by
    filter_upwards [mark_list hh hb hi hm hr s,ht.eventually he] with x hx hy using hx.trans hy.symm
  constructor
  · intro hh'
    exact (ha.mono fun _ hx => hx.mp hh').frequently
  intro hf
  obtain ⟨x,hx,hy⟩ := (hf.and_eventually ha).exists
  exact hy.mpr hx

private theorem either_half (p : ℝ → Prop) :
    (∃ᶠ t in 𝓝[≠] (0:ℝ), p t) ↔
      (∃ᶠ t in 𝓝[>] (0:ℝ), p (sign false * t)) ∨
      (∃ᶠ t in 𝓝[>] (0:ℝ), p (sign true * t)) := by
  simp only [← nhdsGT_sup_nhdsLT,frequently_sup,sign,Bool.false_eq_true,
    ↓reduceIte,one_mul,neg_one_mul]
  have hl : Tendsto Neg.neg (𝓝[<] (0:ℝ)) (𝓝[>] (0:ℝ)) := by simpa using
    (tendsto_neg_nhdsLT (a := (0:ℝ)))
  have hr : Tendsto Neg.neg (𝓝[>] (0:ℝ)) (𝓝[<] (0:ℝ)) := by simpa using
    (tendsto_neg_nhdsGT (a := (0:ℝ)))
  apply or_congr Iff.rfl
  refine ⟨fun hh => hl.frequently (p := fun x => p (-x)) ?_,fun hh => hr.frequently hh⟩
  simpa only [neg_neg] using hh

theorem check_iff (hh : Coefficients machine h B) (hb : Expansion B H)
    (hi : B (0,m) i ≠ 0) (hm : Resolve.Mark B H m ψ) (hp : Represents q P) (z : Bool) :
    Check z h q i m ↔ (z = true ↔ ∃ᶠ x in 𝓝[≠] (0:ℝ), P ![x,ψ x]) := by
  rw [Check,side_iff hh hb hi hm hp,side_iff hh hb hi hm hp,either_half (fun x => P ![x,ψ x])]

end Plane.Foliate.TaylorSign
