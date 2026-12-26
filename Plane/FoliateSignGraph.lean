import Plane.FoliateSignJet

/-!
# Comparing an approximate graph to the implicit graph

The difference in each component factors analytically through the
vertical displacement. If the vertical derivative is nonzero, the
order of the second component measures the order of that displacement.
-/

noncomputable section
namespace Plane.Foliate.Sign
open Euler.Net AlgebraicSeries Filter Topology Polynomial Finset
open Resolve (Jet Expansion)

variable {f g : ℝ → ℝ} {s : ℝ} {A : Jet} {F : Pt → Pt} {n : ℕ}

private theorem difference (hf : Expansion A F) (s : ℝ)
    (hp : AnalyticAt ℝ f 0) (hp0 : f 0 = 0) (hq : AnalyticAt ℝ g 0) (hq0 : g 0 = 0)
    (k : Fin 2) :
    ∃ v : ℝ → ℝ, AnalyticAt ℝ v 0 ∧ v 0 = A (0,1) k ∧
      ∀ᶠ x in 𝓝 (0:ℝ), F (arc s g x) k - F (arc s f x) k = (g x - f x)*v x := by
  let w (p : ℝ × ℝ) : Pt := ![s*p.1, p.2 + f p.1]
  let D (p : ℝ × ℝ) := F (w p) k - F (arc s f p.1) k
  have hw : AnalyticAt ℝ w (0,0) := by
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact analyticAt_const.mul analyticAt_fst
    · exact analyticAt_snd.add (hp.comp_of_eq analyticAt_fst rfl)
  have hw0 : w (0,0) = 0 := by funext i; fin_cases i <;> simp [w,hp0]
  have hd : AnalyticAt ℝ D (0,0) :=
    (((proj k).analyticAt _).comp (hf.analytic.comp_of_eq hw hw0)).sub
      ((along hf s hp hp0 k).comp_of_eq analyticAt_fst rfl)
  have hh : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i < 1, iteratedDeriv i (fun t => D (x,t)) 0 = 0 := by
    apply Eventually.of_forall
    intro x i hi
    simp [show i = 0 by omega,D,w,arc]
  obtain ⟨U,hU,he,hu⟩ := Resolve.Center.divide hd hh
  let u (x : ℝ) := (x,g x - f x)
  have ha : AnalyticAt ℝ u 0 := analyticAt_id.prod (hq.sub hp)
  have hz : u 0 = (0,0) := by simp [u,hq0,hp0]
  refine ⟨fun x => U (u x),hU.comp_of_eq ha hz,?_,?_⟩
  · have h := hu.self_of_nhds
    have hd0 : (fun t => D (0,t)) = (fun t => F ![0,t] k - F (arc s f 0) k) := by
      funext t
      simp [D,w,hp0]
    rw [hd0,iteratedDeriv_fun_sub (hf.axis_series k).analyticAt.contDiffAt
      analyticAt_const.contDiffAt,hf.axis_deriv] at h
    simpa [hz,iteratedDeriv_const] using h.symm
  · have htu : Tendsto u (𝓝 0) (𝓝 (0,0)) := by
      simpa only [hz] using ha.continuousAt.tendsto
    filter_upwards [htu.eventually he] with x hx
    simpa [D,w,u,arc] using hx

theorem Vanish.graph (h : Vanish n (fun x => g x - f x)) (hf : Expansion A F) (s : ℝ)
    (hp : AnalyticAt ℝ f 0) (hp0 : f 0 = 0) (hq : AnalyticAt ℝ g 0) (hq0 : g 0 = 0)
    (k : Fin 2) (i : ℕ) (hi : i < n) :
    iteratedDeriv i (fun x => F (arc s g x) k) 0 =
      iteratedDeriv i (fun x => F (arc s f x) k) 0 := by
  obtain ⟨v,hv,_,he⟩ := difference hf s hp hp0 hq hq0 k
  obtain ⟨p,hp',he'⟩ := h
  apply Vanish.derivs (n := n) _ (along hf s hq hq0 k) (along hf s hp hp0 k) i hi
  refine ⟨fun x => p x * v x,hp'.mul hv,?_⟩
  filter_upwards [he,he'] with x hx hx'
  rw [hx,hx',mul_assoc]

theorem Vanish.back (h : Vanish n (fun x => F (arc s g x) 1)) (hf : Expansion A F)
    (hp : AnalyticAt ℝ f 0) (hp0 : f 0 = 0) (hq : AnalyticAt ℝ g 0) (hq0 : g 0 = 0)
    (hz : ∀ᶠ x in 𝓝 (0:ℝ), F (arc s f x) 1 = 0) (hn : A (0,1) 1 ≠ 0) :
    Vanish n (fun x => g x - f x) := by
  obtain ⟨v,hv,hv0,he⟩ := difference hf s hp hp0 hq hq0 1
  have hne : v 0 ≠ 0 := by rwa [hv0]
  obtain ⟨p,hp',he'⟩ := h
  refine ⟨fun x => p x / v x,hp'.div hv hne,?_⟩
  filter_upwards [he,he',hz,hv.continuousAt.eventually_ne hne] with x hx hx' h₀ hnv
  rw [h₀,sub_zero,hx'] at hx
  rw [← mul_div_assoc,hx,mul_div_cancel_right₀ _ hnv]

theorem approx (hp : AnalyticAt ℝ f 0) (hp0 : f 0 = 0) (n : ℕ) :
    ∃ q : Polynomial ℝ, q.coeff 0 = 0 ∧ Vanish (n+1) (fun x => q.eval x - f x) := by
  let q : Polynomial ℝ := ∑ i ∈ range (n+1),
    C (iteratedDeriv i f 0 / (i.factorial:ℝ)) * X^i
  obtain ⟨p,hp',he⟩ := hp.exists_eventuallyEq_sum_add_pow_mul (n+1)
  have ht : ∀ᶠ x in 𝓝 (0:ℝ), q.eval x - f x = x^(n+1) * (-p x) := by
    filter_upwards [he] with x hx
    have hq : q.eval x =
        ∑ i ∈ range (n+1), (x^i / (i.factorial:ℝ)) • iteratedDeriv i f 0 := by
      unfold q
      rw [eval_finsetSum]
      exact sum_congr rfl fun i _ => by simp; ring
    rw [hq,hx,smul_eq_mul]
    ring
  exact ⟨q,by simpa [hp0,coeff_zero_eq_eval_zero] using ht.self_of_nhds,_,hp'.neg,ht⟩

end Plane.Foliate.Sign
