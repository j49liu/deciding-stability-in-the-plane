import Plane.WeakBox
import Plane.WeakLawDefs

/-! # Order, limit, and lifting of the additive transition -/
noncomputable section
namespace Plane.Weak
open Set Filter Topology Real
open Foliate.Circuit (endpoint_strictAnti ClockRegular)
open Foliate.Circuit.Hyper (barrier barrier_tends)

variable {k : ℕ} {γ q b L t : ℝ} {M f : P → ℝ} {e : OpenPartialHomeomorph P P}
    {U : Set P} {z : ℝ → ℝ}

private def abscissa (k : ℕ) (q s : ℝ) := root k q * exp (-s / (k:ℝ))

private theorem abscissa_eq (hq : 0 < q) (k : ℕ) (L t : ℝ) :
    abscissa k q (L*(1-t)) = path k q L t := by
  rw [path_eq hq]
  unfold abscissa Foliate.Circuit.Hyper.profile
  ring_nf

private def clockVelocity (M : P → ℝ) (k : ℕ) (q γ : ℝ) (p : P) :=
  -slope k γ M (abscissa k q p.1,p.2) * p.2

private theorem regular {y : ℝ} (hq : 0 < q) (γ : ℝ)
    (hm : AnalyticAt ℝ M (path k q L t,y)) :
    ClockRegular (clockVelocity M k q γ) (L*(1-t),y) := by
  let p : P := (L*(1-t),y)
  have hx : AnalyticAt ℝ (fun u : P => abscissa k q u.1) p :=
    analyticAt_const.fun_mul (analyticAt_fst.neg.div_const.rexp)
  have hp : 0 < abscissa k q p.1 := mul_pos (root_pos _ hq) (exp_pos _)
  have hu := (hx.fun_pow k).inv (pow_ne_zero _ hp.ne')
  have hv := hm.comp_of_eq (hx.prod analyticAt_snd)
    (show (abscissa k q p.1,p.2) = _ from Prod.ext (abscissa_eq hq _ _ _) rfl)
  apply ClockRegular.of_analytic
  exact ((hu.add analyticAt_const).add (hx.fun_mul hv)).neg.fun_mul analyticAt_snd

theorem Additive.transition (h : Additive f k γ M e) (hu : U ∈ 𝓝 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ q in atTop, 0 < q ∧ ∀ b ∈ Ioo 0 ε,
      ∀ E, Reaches M k q γ b E →
        StrictMonoOn (E ∘ length k q) (Ioo 0 (root k q)) ∧
        Tendsto (E ∘ length k q) (𝓝[>] 0) (𝓝[>] 0) ∧
        ∀ x ∈ Ioo 0 (root k q), ∃ w : ℝ → P, w 0 = e.symm (x,b) ∧
          w 1 = e.symm (root k q,E (length k q x)) ∧
          ∀ t ∈ Icc (0:ℝ) 1, w t ∈ U ∧ 0 < (w t).1 ∧ 0 < (w t).2 ∧
            ∃ r : ℝ, length k q x < r ∧ HasDerivAt w (r • field f (w t)) t := by
  obtain ⟨ε,hε,hb⟩ := h.box hu
  refine ⟨ε,hε,?_⟩
  filter_upwards [hb] with q hq
  obtain ⟨hp,hbox⟩ := hq
  refine ⟨hp,?_⟩
  intro b hb E hE
  have hm : StrictAntiOn E (Ioi 0) := by
    apply endpoint_strictAnti (V := clockVelocity M k q γ) (b := b)
    intro L hL
    obtain ⟨y,h₀,h₁,hd⟩ := hE L hL
    have hh := hbox b L hb hL y h₀ hd
    refine ⟨y,h₀,h₁,?_,?_⟩
    · intro t ht
      refine (hh t (Ioc_subset_Icc_self ht)).bound.trans_lt ?_
      exact mul_lt_of_lt_one_right hb.1 (exp_lt_one_iff.mpr
        (mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos one_pos hL)) ht.1))
    intro t ht
    refine ⟨?_,regular hp γ (hh t ht).analytic⟩
    convert! hd t ht using 1
    rw [velocity_eq h.order hp,clockVelocity]
    simp only [abscissa_eq hp]
    ring
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy hxy
    exact hm (ends h.order hp hy).1 (ends h.order hp hx).1
      (length_anti h.order hp hx.1 hy.1 hxy)
  · have ht : ∀ᶠ L in atTop, 0 < E L ∧ E L ≤ barrier b L 1 1 := by
      filter_upwards [eventually_gt_atTop 0] with L hL
      obtain ⟨y,h₀,h₁,hd⟩ := hE L hL
      have hs := hbox b L hb hL y h₀ hd 1 (right_mem_Icc.mpr zero_le_one)
      rw [← h₁]
      exact ⟨hs.height.1,hs.bound⟩
    have hv : Tendsto E atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (barrier_tends b one_pos) (ht.mono fun _ hh => hh.1.le)
        (ht.mono fun _ hh => hh.2),ht.mono fun _ hh => hh.1⟩
    exact hv.comp (length_tends h.order hp)
  intro x hx
  obtain ⟨hL,h₀,h₁⟩ := ends h.order hp hx
  obtain ⟨y,hy,hy',hd⟩ := hE _ hL
  refine ⟨lift e k q (length k q x) y,by rw [lift,h₀,hy],by rw [lift,h₁,hy'],?_⟩
  intro t ht
  have hs := hbox b _ hb hL y hy hd t ht
  exact ⟨hs.mem,hs.fst,hs.snd,hs.motion⟩

end Plane.Weak
