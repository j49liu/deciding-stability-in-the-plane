import Plane.FoliateSignGraph
import Plane.FoliateSignLeading

/-!
# A finite sign test on a nonsingular implicit graph

A polynomial that solves the second component through degree n agrees
with the implicit graph through that degree. Thus the first nonzero
coefficient of the first component on the graph can be certified by
two finite compositions.
-/

noncomputable section
namespace Plane.Foliate
open Euler.Net Filter Topology Polynomial
open Resolve (Jet Expansion)

namespace Sign
variable {A : Jet} {F : Pt → Pt} {s t : ℝ} {f : ℝ → ℝ}

theorem graph_sign (hf : Expansion A F) (hp : AnalyticAt ℝ f 0) (hp0 : f 0 = 0)
    (hv : ∀ᶠ x in 𝓝 (0:ℝ), F (arc s f x) 1 = 0) (hn : A (0,1) 1 ≠ 0)
    (hs : s ≠ 0) (ht : t ≠ 0) :
    (∀ᶠ x in 𝓝[>] (0:ℝ), 0 < t * F (arc s f x) 0) ↔
      ∃ n q, CurveTest A s t n q := by
  rw [positive_iff (along hf s hp hp0 0) ht]
  have hv' (i : ℕ) : iteratedDeriv i (fun x => F (arc s f x) 1) 0 = 0 := by
    have he : (fun x => F (arc s f x) 1) =ᶠ[𝓝 0] fun _ => 0 := hv
    rw [he.iteratedDeriv_eq i,iteratedDeriv_const,ite_self]
  have match_jet {n : ℕ} {q : Polynomial ℝ} (hq : q.coeff 0 = 0)
      (h : Vanish (n+1) (fun x => q.eval x - f x)) (k : Fin 2) (i : ℕ) (hi : i ≤ n) :
      iteratedDeriv i (fun x => F (arc s f x) k) 0 =
        (i.factorial:ℝ) * curveCoeff A s q k i := by
    rw [← h.graph hf s hp hp0 (poly_analytic q)
      (by simpa only [coeff_zero_eq_eval_zero] using hq) k i (Nat.lt_succ_of_le hi)]
    exact curve_deriv hf hs hq k i
  constructor
  · rintro ⟨n,hl,hh⟩
    obtain ⟨q,hq,h⟩ := approx hp hp0 n
    refine ⟨n,q,hq,?_,?_,?_⟩
    · intro i hi
      have he := hv' i
      rw [match_jet hq h 1 i hi] at he
      exact (mul_eq_zero.mp he).resolve_left (by positivity)
    · intro i hi
      have he := hl i hi
      rw [match_jet hq h 0 i hi.le] at he
      exact (mul_eq_zero.mp he).resolve_left (by positivity)
    · rwa [match_jet hq h 0 n le_rfl,factorial_pos_iff] at hh
  · rintro ⟨n,q,hq,hy,hl,hh⟩
    have hq0 : q.eval 0 = 0 := by rwa [← coeff_zero_eq_eval_zero]
    have hzero : Vanish (n+1) (fun x => F (arc s q.eval x) 1) := by
      apply (vanish_iff (along hf s (poly_analytic q) hq0 1)).mpr
      intro i hi
      rw [curve_deriv hf hs hq,hy i (Nat.le_of_lt_succ hi),mul_zero]
    have h := hzero.back hf hp hp0 (poly_analytic q) hq0 hv hn
    refine ⟨n,?_,?_⟩
    · intro i hi
      rw [match_jet hq h 0 i hi.le,hl i hi,mul_zero]
    · rwa [match_jet hq h 0 n le_rfl,factorial_pos_iff]

end Sign

theorem polynomial_sign {A : Jet} {F : Pt → Pt} {ψ : ℝ → ℝ} {s t : ℝ}
    (hf : Expansion A F) (_ha : Alone F) (_hz : F 0 = 0)
    (hp : AnalyticAt ℝ ψ 0) (hp0 : ψ 0 = 0)
    (hv : ∀ᶠ x in 𝓝 (0:ℝ), F ![x,ψ x] 1 = 0) (hn : A (0,1) 1 ≠ 0)
    (hs : s ≠ 0) (ht : t ≠ 0) :
    (∀ᶠ x in 𝓝[>] (0:ℝ), 0 < t * F ![s*x,ψ (s*x)] 0) ↔
      ∃ (n : ℕ) (q : Polynomial ℝ), CurveTest A s t n q := by
  have hu : AnalyticAt ℝ (fun x : ℝ => s*x) 0 := analyticAt_const.mul analyticAt_id
  have hx : Tendsto (fun x : ℝ => s*x) (𝓝 0) (𝓝 0) := by
    simpa using hu.continuousAt.tendsto
  exact Sign.graph_sign hf (hp.comp_of_eq hu (mul_zero s)) (by simp [hp0])
    (hx.eventually hv) hn hs ht

end Plane.Foliate
