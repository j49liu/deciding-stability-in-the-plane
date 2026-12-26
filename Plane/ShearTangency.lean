import Plane.ShearTangencyNormal

/-!
# Invariance after a shear and maximal division

At each point on the graph hold its normal fixed, pair it with the raw
numerator and take the vertical derivative. In the shifted variable the
product has the required power as a factor, so one coefficient suffices.
-/

noncomputable section
namespace Plane.Foliate.Route
open Euler.Net Filter Topology
open Resolve (Expansion Jet)
open Branch (Chart path graph_tends tangencyNumerator)

variable {v : ℕ → Pt → ℝ} {p : Pair} {e a k : ℕ} {Q : Chain.Poly} {P : Pt → ℝ}
  {ψ : ℝ → ℝ} {A B : Jet} {F G : Pt → Pt}

private theorem normal_derivative {f g b : ℝ → ℝ} {u : ℝ} (r s : ℝ)
    (hf : AnalyticAt ℝ f u) (hg : AnalyticAt ℝ g u) (hb : AnalyticAt ℝ b 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), r * f (t+u) + s * g (t+u) = t ^ k * b t) :
    r * iteratedDeriv k f u + s * iteratedDeriv k g u = (k.factorial:ℝ) * b 0 := by
  let H := fun y => r * f y + s * g y
  have hh : (fun t => H (t+u)) =ᶠ[𝓝 0] (fun t => t^k) * b := he
  have hd := hh.iteratedDeriv_eq k
  simp only [iteratedDeriv_comp_add_const k H u,zero_add] at hd
  rw [iteratedDeriv_mul (by fun_prop) hb.contDiffAt,Finset.sum_eq_single k] at hd
  · have hr : AnalyticAt ℝ (fun y => r * f y) u := analyticAt_const.mul hf
    have hs : AnalyticAt ℝ (fun y => s * g y) u := analyticAt_const.mul hg
    unfold H at hd
    rw [iteratedDeriv_fun_add hr.contDiffAt hs.contDiffAt,
      iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero] at hd
    simpa using hd
  · intro i _ hi
    rw [iteratedDeriv_fun_pow_zero]
    simp [hi]
  simp

private def contact (v : ℕ → Pt → ℝ) (Q : Chain.Poly) (ψ : ℝ → ℝ) (p : Pair) (k : ℕ)
    (x : ℝ) :=
  normalX (Chain.eval v Q) ψ x * iteratedDeriv k (fun y => Chain.eval v p.1 ![x,y]) (ψ x) +
  normalY (Chain.eval v Q) ψ x * iteratedDeriv k (fun y => Chain.eval v p.2 ![x,y]) (ψ x)

private theorem vertical_analytic (x y : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => (![x,t]:Pt)) y := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact analyticAt_const
  exact analyticAt_id

private theorem contact_formula (h : Chart e Q a v P ψ)
    {W : Pt → ℝ} (hw : AnalyticAt ℝ W 0)
    (hx : ∀ᶠ z in 𝓝 (0:Pt), pair p v z = W z • F z) (hg : Expansion B G)
    (he : ∀ᶠ z in 𝓝 (0:Pt), sheared F ψ z = z 1 ^ k • G z) :
    ∀ᶠ x in 𝓝 (0:ℝ), contact v Q ψ p k x =
      (k.factorial:ℝ) * (normalY (Chain.eval v Q) ψ x * W ![x,ψ x] * G ![x,0] 1) := by
  have ht := graph_tends h
  have ht' : Tendsto (fun x : ℝ => (![x,0]:Pt)) (𝓝 0) (𝓝 0) :=
    Resolve.graph_near (φ := fun _ => 0) analyticAt_const rfl
  have hp (q : Chain.Poly) : AnalyticAt ℝ (Chain.eval v q) 0 := h.system.poly q
  filter_upwards [(graph_normal h).1,ht.eventually hx.eventually_nhds,
    ht'.eventually he.eventually_nhds,ht.eventually hw.eventually_analyticAt,
    ht'.eventually hg.analytic.eventually_analyticAt,ht.eventually (hp p.1).eventually_analyticAt,
    ht.eventually (hp p.2).eventually_analyticAt] with x hn hx he hw hg h₁ h₂
  let r := normalX (Chain.eval v Q) ψ x
  let s := normalY (Chain.eval v Q) ψ x
  have hu : AnalyticAt ℝ (fun t : ℝ => (![x,t+ψ x]:Pt)) 0 :=
    (vertical_analytic x (ψ x)).comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add _)
  have hw' := hw.comp_of_eq hu (by simp [path])
  have hg' := ((AlgebraicSeries.proj 1).analyticAt _).comp
    (hg.comp_of_eq (vertical_analytic x 0) rfl)
  let b := fun t => s * W ![x,t+ψ x] * G ![x,t] 1
  have hb : AnalyticAt ℝ b 0 := (analyticAt_const.mul hw').mul hg'
  have hq : ∀ᶠ t in 𝓝 (0:ℝ), r * Chain.eval v p.1 ![x,t+ψ x] +
      s * Chain.eval v p.2 ![x,t+ψ x] = t ^ k * b t := by
    have hv : Tendsto (fun t : ℝ => (![x,t+ψ x]:Pt)) (𝓝 0) (𝓝 (path ψ x)) := by
      simpa only [zero_add,path] using hu.continuousAt.tendsto
    filter_upwards [hv.eventually hx,
      (vertical_analytic x 0).continuousAt.tendsto.eventually he] with t hx he
    have h₀ : Chain.eval v p.1 ![x,t+ψ x] = W ![x,t+ψ x] * F ![x,t+ψ x] 0 :=
      congrFun hx 0
    have h₁ : Chain.eval v p.2 ![x,t+ψ x] = W ![x,t+ψ x] * F ![x,t+ψ x] 1 :=
      congrFun hx 1
    have hh : F ![x,t+ψ x] 1 - deriv ψ x * F ![x,t+ψ x] 0 = t^k * G ![x,t] 1 :=
      congrFun he 1
    have hr : r = -(deriv ψ x * s) := eq_neg_of_add_eq_zero_left hn
    rw [hr,h₀,h₁]
    dsimp only [b]
    linear_combination (s * W ![x,t+ψ x]) * hh
  have hf₁ : AnalyticAt ℝ (fun y => Chain.eval v p.1 ![x,y]) (ψ x) :=
    h₁.comp_of_eq (vertical_analytic x (ψ x)) rfl
  have hf₂ : AnalyticAt ℝ (fun y => Chain.eval v p.2 ![x,y]) (ψ x) :=
    h₂.comp_of_eq (vertical_analytic x (ψ x)) rfl
  simpa only [contact,r,s,b,zero_add] using normal_derivative r s hf₁ hf₂ hb hq

theorem flags (h : Chart e Q a v P ψ)
    (hx : Resolve.Exceptional (some false) (pair p v) F)
    (hf : Expansion A F) (hg : Expansion B G)
    (he : ∀ᶠ z in 𝓝 (0:Pt), sheared F ψ z = z 1 ^ k • G z) :
    (Inv B false ↔ Inv A false) ∧
    (Inv B true ↔ ∀ᶠ x in 𝓝 (0:ℝ),
      Chain.eval v (tangencyNumerator e Q p.1 p.2 k) ![x,ψ x] = 0) := by
  refine ⟨flag_exceptional h.origin hf hg he,?_⟩
  rw [flag_horizontal hg,h.tangency]
  change (∀ᶠ x in 𝓝 (0:ℝ), G ![x,0] 1 = 0) ↔
    ∀ᶠ x in 𝓝 (0:ℝ), contact v Q ψ p k x = 0
  obtain ⟨r,t,U,_,ht,hu,hn,hx⟩ := hx
  obtain rfl : t = 0 := ht (by decide)
  let W := fun z : Pt => z 0 ^ r * U z
  have hw : AnalyticAt ℝ W 0 := (((AlgebraicSeries.proj 0).analyticAt _).pow r).mul hu
  have hh := contact_formula (p := p) h hw (F := F) (by simpa [W] using hx) hg he
  have ha : AnalyticAt ℝ (fun x => G ![x,0] 1) 0 :=
    by simpa [Chain.ray] using (Chain.ray_series hg 0 1).analyticAt
  apply cancel_axis ha
  · filter_upwards [hh] with x hx hg using by rw [hx,hg,mul_zero,mul_zero]
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,(graph_normal h).2,self_mem_nhdsWithin,
    ((graph_tends h).eventually (hu.continuousAt.eventually_ne hn)).filter_mono
      nhdsWithin_le_nhds] with x hx hy hne ht
  intro hs
  have hW : W ![x,ψ x] ≠ 0 := mul_ne_zero (pow_ne_zero _ hne) ht
  rw [hx] at hs
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (by positivity))).resolve_left
    (mul_ne_zero hy hW)

end Plane.Foliate.Route
