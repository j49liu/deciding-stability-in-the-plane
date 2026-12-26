import Plane.ShearDivideDefs

/-!
# Division by the common graph factor

Vertical derivatives detect the common order of vanishing. A derivative
of that order is nonzero on the punctured graph, so the analytic quotient
has no zeros there. Off the graph the change of coordinates is invertible.
-/

noncomputable section
namespace Plane.Foliate.Route
open Euler.Net AlgebraicSeries Filter Topology
open Resolve (along GermMap Jet Expansion graph_near)

variable {A : Jet} {F : GermMap} {ψ : ℝ → ℝ} {k : ℕ}

theorem Graph.exact (h : Graph F ψ) (hf : Expansion A F) (ha : AnalyticAt ℝ ψ 0)
    (hz : ψ 0 = 0) (hn : ∃ j, A (0,j) ≠ 0) : ∃ k, Exact F ψ k := by
  classical
  have h₀ : Vanishing F ψ 1 := by
    intro i j hj
    obtain rfl : j = 0 := by omega
    refine (hf.along_analytic ha hz i 0).eventually_eq_zero_or_eventually_ne_zero.resolve_right ?_
    intro he
    have ht : ∀ᶠ x in 𝓝[≠] (0:ℝ), (![x,ψ x] : Pt) ≠ 0 →
        (F ![x,ψ x] = 0 ↔ (![x,ψ x] : Pt) 1 = ψ ((![x,ψ x] : Pt) 0)) :=
      ((graph_near ha hz).eventually h).filter_mono nhdsWithin_le_nhds
    obtain ⟨x,hx,hx',hx₀⟩ := (he.and (ht.and self_mem_nhdsWithin)).exists
    have nh : (![x,ψ x] : Pt) ≠ 0 := fun hv => hx₀ (congrFun hv 0)
    apply hx
    simpa [along] using congrFun ((hx' nh).mpr rfl) i
  have fail : ∃ m, ¬ Vanishing F ψ (m+1) := by
    obtain ⟨j,hj⟩ := hn
    refine ⟨j,fun hv => hj ?_⟩
    funext i
    have hv' := (hv i j (Nat.lt_succ_self j)).self_of_nhds
    rw [along,hz,hf.axis_deriv] at hv'
    exact (mul_eq_zero.mp hv').resolve_left (by positivity)
  let m := Nat.find fail
  have hh : ¬ Vanishing F ψ (m+1) := Nat.find_spec fail
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e] at hh
    exact hh h₀
  refine ⟨m,hm,?_,hh⟩
  have hv : Vanishing F ψ (m-1+1) := of_not_not (Nat.find_min fail (show m-1 < m by omega))
  rwa [Nat.sub_add_cancel hm] at hv

private def rect (F : GermMap) (ψ : ℝ → ℝ) (i : Fin 2) (p : ℝ × ℝ) :=
  F ![p.1,p.2 + ψ p.1] i

private theorem rect_deriv (F : GermMap) (ψ : ℝ → ℝ) (i : Fin 2) (x : ℝ) (j : ℕ) :
    iteratedDeriv j (fun t => rect F ψ i (x,t)) 0 = along F i j ψ x := by
  unfold along rect
  rw [iteratedDeriv_comp_add_const j (fun t => F ![x,t] i) (ψ x)]
  simp only [zero_add]

private theorem Vanishing.divide (hv : Vanishing F ψ k) (hf : Expansion A F)
    (ha : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) (i : Fin 2) :
    ∃ g : ℝ × ℝ → ℝ, AnalyticAt ℝ g (0,0) ∧
      (∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), rect F ψ i p = p.2^k * g p) ∧
      ∀ᶠ x in 𝓝 (0:ℝ), along F i k ψ x = (k.factorial:ℝ) * g (x,0) := by
  let f (p : ℝ × ℝ) : Pt := ![p.1,p.2 + ψ p.1]
  have h : AnalyticAt ℝ f (0,0) := by
    apply analyticAt_pi_iff.mpr
    intro l
    fin_cases l
    · exact analyticAt_fst
    · exact analyticAt_snd.add (ha.comp_of_eq analyticAt_fst rfl)
  have h₀ : f (0,0) = 0 := by funext l; fin_cases l <;> simp [f,hz]
  have hr : AnalyticAt ℝ (rect F ψ i) (0,0) :=
    ((proj i).analyticAt _).comp (hf.analytic.comp_of_eq h h₀)
  have hd : ∀ᶠ x in 𝓝 (0:ℝ), ∀ j < k, iteratedDeriv j (fun t => rect F ψ i (x,t)) 0 = 0 := by
    simp only [rect_deriv]
    exact (eventually_all_finite (Set.finite_Iio k)).mpr (hv i)
  simpa only [rect_deriv] using Resolve.Center.divide hr hd

private theorem Exact.nonzero (hk : Exact F ψ k) (hf : Expansion A F)
    (ha : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) :
    ∃ i, ∀ᶠ x in 𝓝 (0:ℝ), x ≠ 0 → along F i k ψ x ≠ 0 := by
  have hkne : ∃ i, ¬ ∀ᶠ x in 𝓝 (0:ℝ), along F i k ψ x = 0 := by
    by_contra h
    apply hk.2.2
    intro i j hj
    by_cases he : j < k
    · exact hk.2.1 i j he
    obtain rfl : j = k := by omega
    exact of_not_not (fun hh => h ⟨i,hh⟩)
  obtain ⟨i,hi⟩ := hkne
  have hn := (hf.along_analytic ha hz i k).eventually_eq_zero_or_eventually_ne_zero.resolve_left hi
  exact ⟨i,eventually_nhdsWithin_iff.mp hn⟩

theorem Graph.divide (h : Graph F ψ) (hf : Expansion A F) (ha : AnalyticAt ℝ ψ 0)
    (hz : ψ 0 = 0) (hk : Exact F ψ k) :
    ∃ G B, Expansion B G ∧ Alone G ∧ (∀ᶠ z in 𝓝 (0:Pt), sheared F ψ z = z 1 ^ k • G z) := by
  obtain ⟨i,hh⟩ := hk.nonzero hf ha hz
  choose g hg he hd using hk.2.1.divide hf ha hz
  let p := fun z : Pt => (z 0,z 1)
  have hp : AnalyticAt ℝ p 0 := ((proj 0).analyticAt _).prod ((proj 1).analyticAt _)
  have ht : Tendsto p (𝓝 0) (𝓝 (0,0)) := hp.continuousAt.tendsto
  let U := fun z : Pt => fun l : Fin 2 => g l (p z)
  have hu : AnalyticAt ℝ U 0 := analyticAt_pi_iff.mpr (fun l => (hg l).comp_of_eq hp rfl)
  have hF : ∀ᶠ z in 𝓝 (0:Pt), F (shear ψ z) = z 1^k • U z := by
    filter_upwards [ht.eventually (eventually_all.mpr he)] with z h
    funext l
    exact h l
  let G := fun z : Pt => (![U z 0,U z 1 - deriv ψ (z 0) * U z 0] : Pt)
  have hG : AnalyticAt ℝ G 0 := by
    have hx := ((proj 0).analyticAt _).comp hu
    apply analyticAt_pi_iff.mpr
    intro l
    fin_cases l
    · exact hx
    exact (((proj 1).analyticAt _).comp hu).sub
      ((ha.deriv.comp_of_eq ((proj 0).analyticAt _) rfl).mul hx)
  obtain ⟨B,hB⟩ := BlowupLift.Taylor.of_analytic hG
  refine ⟨G,B,hB,?_,?_⟩
  · have tx : Tendsto (fun z : Pt => z 0) (𝓝 0) (𝓝 (0:ℝ)) := (continuous_apply 0).continuousAt
    have ts : Tendsto (shear ψ) (𝓝 0) (𝓝 0) := by
      simpa only [shear_zero hz] using (shear_analytic ha).continuousAt.tendsto
    filter_upwards [tx.eventually hh,tx.eventually (hd i),ts.eventually h,hF] with z hn hd hf hF hzG
    have hu0 : U z 0 = 0 := congrFun hzG 0
    have hu1 : U z 1 = 0 := by
      have hy : U z 1 - deriv ψ (z 0) * U z 0 = 0 := congrFun hzG 1
      simpa [hu0] using hy
    have hu : U z = 0 := by funext l; fin_cases l; exact hu0; exact hu1
    have hfg : F (shear ψ z) = 0 := by rw [hF,hu,smul_zero]
    have hzy : z 1 = 0 := by
      by_cases hsh : shear ψ z = 0
      · have hx : z 0 = 0 := congrFun hsh 0
        have hy : z 1 + ψ (z 0) = 0 := congrFun hsh 1
        simpa [hx,hz] using hy
      have he' : z 1 + ψ (z 0) = ψ (z 0) := (hf hsh).mp hfg
      exact add_right_cancel (he'.trans (zero_add _).symm)
    have hzx : z 0 = 0 := by
      by_contra hx
      apply hn hx
      have hi' : g i (z 0,z 1) = 0 := congrFun hu i
      rw [hzy] at hi'
      rw [hd,hi',mul_zero]
    funext l
    fin_cases l
    · exact hzx
    exact hzy
  · filter_upwards [hF] with z he
    funext l
    fin_cases l <;> simp [sheared,he,G]
    ring

end Plane.Foliate.Route
