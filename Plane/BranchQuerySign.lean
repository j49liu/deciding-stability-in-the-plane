import Plane.BranchIdentity
import Plane.BranchQueryDefs
import Plane.ResolveShift

/-! # The first nonzero coefficient on either side of an implicit branch -/

noncomputable section
namespace Plane.Branch
open Chain Euler.Net Filter Topology
open Isolates.Level (read)
open BlowupJet (sign sign_ne)

/-- The direction and the requested sign are both represented by
`BlowupJet.sign`. The factor raised to the order accounts for parity. -/
def Signed (e : ℕ) (A B : Poly) (a : ℕ) (s t : Bool) : Prop :=
  ∃ n : ℕ, (∀ j < n, ∃ x, Hit e A B a j x ∧ read x = 0) ∧
    ∃ x, Hit e A B a n x ∧ 0 < sign t * (sign s ^ n * read x)

variable {e a : ℕ} {A B : Poly} {v : ℕ → Pt → ℝ} {P : Pt → ℝ} {ψ : ℝ → ℝ}
  {s t : Bool}

theorem Chart.signed (h : Chart e A a v P ψ) (hs : Signed e A B a s t) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < sign t * restrict v ψ B (sign s * x) := by
  obtain ⟨n,hz,x,hx,ht⟩ := hs
  let f := restrict v ψ B
  let g := fun u : ℝ => f (sign s * u)
  have hf : AnalyticAt ℝ f 0 := restrict_analytic h.system h.curve h.origin B
  have hg : AnalyticAt ℝ g 0 :=
    hf.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero (sign s))
  have he (j b : ℕ) (hb : Hit e A B a j b) :
      iteratedDeriv j g 0 = (j.factorial:ℝ) * (sign s ^ j * read b) := by
    have hc : PowerSeries.coeff j (jet f) = read b := (h.hit B j b).mp hb
    rw [jet_coeff,div_eq_iff (by positivity)] at hc
    have hr : iteratedDeriv j g 0 = sign s ^ j * iteratedDeriv j f 0 := by
      simpa only [add_zero,mul_zero] using Resolve.shifted_deriv f (sign s) 0 0 j
    rw [hr,hc,mul_comm (read b),mul_left_comm]
  apply (Foliate.Sign.positive_iff hg (sign_ne t)).mpr
  refine ⟨n,fun j hj => ?_,?_⟩
  · obtain ⟨b,hb,hb'⟩ := hz j hj
    rw [he _ _ hb,hb',mul_zero,mul_zero]
  rwa [he _ _ hx,Foliate.Sign.factorial_pos_iff]

theorem Chart.options (h : Chart e A a v P ψ) (B : Poly) (s : Bool) :
    Accept e A B a (tangent e A) ∨ Signed e A B a s false ∨ Signed e A B a s true := by
  classical
  by_cases hz : jet (restrict v ψ B) = 0
  · exact .inl ((h.accept B).mpr hz)
  have hm : ∃ j, ∃ x, Hit e A B a j x ∧ read x ≠ 0 := (h.reject B).mpr hz
  let n := Nat.find hm
  obtain ⟨x,hx,hx'⟩ := Nat.find_spec hm
  have hl (j : ℕ) (hj : j < n) : ∃ b, Hit e A B a j b ∧ read b = 0 := by
    obtain ⟨b,hb⟩ := h.obtain_hit B j
    exact ⟨b,hb,by_contra fun hh => Nat.find_min hm hj ⟨b,hb,hh⟩⟩
  right
  rcases lt_or_gt_of_ne (mul_ne_zero (pow_ne_zero n (sign_ne s)) hx') with hneg|hpos
  · exact .inr ⟨n,hl,x,hx,by rwa [show sign true = -1 by rfl,neg_one_mul,neg_pos]⟩
  exact .inl ⟨n,hl,x,hx,by rwa [show sign false = 1 by rfl,one_mul]⟩

/-- All three certificates simultaneously agree with their pointwise
tests throughout a sufficiently short positive interval. -/
theorem Chart.classify (h : Chart e A a v P ψ) (B : Poly) (s : Bool) :
    ∀ᶠ x in 𝓝[>] (0:ℝ),
      (Accept e A B a (tangent e A) ↔ restrict v ψ B (sign s * x) = 0) ∧
      (Signed e A B a s false ↔ 0 < restrict v ψ B (sign s * x)) ∧
      (Signed e A B a s true ↔ restrict v ψ B (sign s * x) < 0) := by
  have hz : ∀ᶠ x in 𝓝[>] (0:ℝ), Accept e A B a (tangent e A) →
      restrict v ψ B (sign s * x) = 0 := by
    by_cases h0 : Accept e A B a (tangent e A)
    · have he := (jet_zero (restrict_analytic h.system h.curve h.origin B)).mp
        ((h.accept B).mp h0)
      have ht : Tendsto (fun x : ℝ => sign s * x) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
          (a := sign s)
      exact (ht.eventually he).mono fun _ hh _ => hh
    exact .of_forall fun _ hh => (h0 hh).elim
  have hv (b : Bool) : ∀ᶠ x in 𝓝[>] (0:ℝ), Signed e A B a s b →
      0 < sign b * restrict v ψ B (sign s * x) := by
    by_cases hh : Signed e A B a s b
    · exact (h.signed hh).mono fun _ hi _ => hi
    exact .of_forall fun _ hi => (hh hi).elim
  filter_upwards [hz,hv false,hv true] with x h0 hp hn
  simp only [sign,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,neg_pos] at hp hn
  refine ⟨⟨h0,fun he => ?_⟩,⟨hp,fun he => ?_⟩,⟨hn,fun he => ?_⟩⟩
  · exact (h.options B s).resolve_right fun hh =>
      hh.elim (fun u => (hp u).ne' he) (fun u => (hn u).ne he)
  · exact ((h.options B s).resolve_left fun u => he.ne' (h0 u)).resolve_right fun u =>
      (hn u).not_ge he.le
  exact ((h.options B s).resolve_left fun u => he.ne (h0 u)).resolve_left fun u =>
    (hp u).not_ge he.le

end Plane.Branch
