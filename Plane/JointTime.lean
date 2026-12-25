import Plane.JointStrip
import Plane.OscInversion

/-!
# The joint criterion after a positive change of speed

The multiplier clears the denominator of the interpolation weight.
On each invariant circle it is constant, so the parametrization changes
only by a constant factor. In the exterior it preserves the inequalities
in the definition of `Near`.
-/
noncomputable section
namespace Plane.Joint
open Evolution Set Real Escape

def rescaled (K : ℝ → ℝ) (G : ℂ → ℂ) (z : ℂ) :=
  (exp (-4*‖z‖^2) + (K (‖z‖^2) - 1)^2) • combined K G z

@[simp] theorem rescaled_zero (K : ℝ → ℝ) (H : Formula) (e : ℕ) :
    rescaled K (aux H e) 0 = 0 := by
  have h : aux H e 0 = 0 := by apply Complex.ext <;> simp [aux]
  simp [rescaled,combined,h]

variable {U V : ℕ → ℕ → Prop} {K : ℕ → ℝ → ℝ} {H : Formula} {e j : ℕ}
  {G : ℂ → ℂ} {f b g : Evolution ℂ}

theorem near_rescaled {R : ℝ} (hn : Near (combined (K j) (aux H e)) H e R) :
    Near (rescaled (K j) (aux H e)) H e R := by
  intro z hz
  obtain ⟨c,w,hc,hw,hf⟩ := hn z hz
  refine ⟨(exp (-4*‖z‖^2) + (K j (‖z‖^2) - 1)^2) * c,w,by positivity,hw,?_⟩
  rw [rescaled,hf,Complex.real_smul,Complex.ofReal_mul,mul_assoc]

theorem rescaled_ring (hf : ODE.Realizes f (rescaled (K j) G)) (z : ℂ)
    (hz : K j (‖z‖ ^ 2) = 1) (t : ℝ) (ht : 0 ≤ t) : ‖f.run z t‖ = ‖z‖ := by
  let ω := exp (-4*‖z‖^2) * exp (- (‖z‖^2)^2) * exp (-8*‖z‖^2)
  let γ (u : ℝ) := Complex.exp (((ω*u:ℝ):ℂ)*Complex.I)*z
  have hn (u : ℝ) : ‖γ u‖ = ‖z‖ := by simp only [γ,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  have hs : ODE.Solves (rescaled (K j) G) z γ := by
    refine ⟨by simp [γ],fun u _ => ?_⟩
    have hd := (((((hasDerivAt_id' u).const_mul ω).ofReal_comp).mul_const Complex.I).cexp).mul_const z
    convert! hd.hasDerivWithinAt using 1
    simp only [rescaled,combined,hn,hz,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,Complex.real_smul,
      Complex.ofReal_zero,zero_add]
    simp only [γ,ω,Complex.ofReal_mul,Complex.ofReal_one]
    ring
  rw [(hf.maximal _ _ hs _ ht).2,hn]

theorem rescaled_finite (hk : Cross.Data V K) (hf : ODE.Realizes f (rescaled (K j) G))
    (hi : Inverted f b g) (hl : g.LAS) : Set.Finite {n | V j n} := by
  by_contra hinf
  obtain ⟨R,hR,hv⟩ := hi.visits_of_las hl
  obtain ⟨m,hm⟩ := exists_nat_gt (R^2)
  obtain ⟨n,hn,hmn⟩ := Set.Infinite.exists_gt (show Set.Infinite {n | V j n} from hinf) m
  obtain ⟨s,hs,hK⟩ := hk.large _ _ hn
  have hh := (hm.trans (Nat.cast_lt.mpr hmn)).trans hs
  have hp := (sq_nonneg _).trans hh.le
  let z : ℂ := √s
  have he : ‖z‖^2 = s := by simp [z,Real.sq_sqrt hp]
  obtain ⟨t,ht,_,ht'⟩ := hv z
  rw [rescaled_ring hf z (he.symm ▸ hK) t ht] at ht'
  nlinarith [norm_nonneg z]

theorem rescaled_las (hh : BandScore U H) (hk : Cross.Data V K)
    (hi : Inverted f b g) (ho : ODE.Realizes f (rescaled (K j) (aux H e))) :
    g.LAS ↔ (∀ n, 1 ≤ n → U e n) ∧ Set.Finite {n | V j n} := by
  have he (h : Set.Finite {n | V j n}) : g.LAS ↔ ∀ n, 1 ≤ n → U e n := by
    obtain ⟨a,ha⟩ := hk.tail _ h
    have hp : 8 ≤ max 8 a := le_max_left _ _
    have hr : a ≤ max 8 a := le_max_right _ _
    have hn : ∀ s : ℝ, (max 8 a)^2 ≤ s → 2 < K j s := fun s hs =>
      ha s (by nlinarith [le_abs_self s])
    exact (near_rescaled (near_combined hp hn)).las hh hp hi ho
  exact ⟨fun hl => let h := rescaled_finite hk ho hi hl; ⟨(he h).mp hl,h⟩,
    fun ⟨h,h'⟩ => (he h').mpr h⟩

theorem rescaled_las_iff (hh : BandScore U H) (hk : Cross.Data V K)
    {L : NNReal} (hl : LipschitzWith L (rescaled (K j) (aux H e))) :
    ODE.LAS (invField (rescaled (K j) (aux H e))) ↔
      (∀ n, 1 ≤ n → U e n) ∧ Set.Finite {n | V j n} := by
  obtain ⟨f,b,g,hf,_,hi,hg,_⟩ := LocalFlow.inverted_exists_lip (rescaled_zero _ _ _) hl
  have hs (x : ℂ) : ODE.Solves (rescaled (K j) (aux H e)) x (f.run x) :=
    ⟨f.start x, fun t ht => (hf x t ht (hi.original x t ht)).hasDerivWithinAt⟩
  have ho : ODE.Realizes f (rescaled (K j) (aux H e)) :=
    ⟨fun x _ => hs x,fun x γ hγ t ht =>
      ⟨hi.original x t ht,(hs x).unique hγ hl.locallyLipschitz ht⟩⟩
  exact hg.las.symm.trans (rescaled_las hh hk hi ho)

open Index Rates

theorem rescaled_complete (hh : BandScore Shift H) (hk : Cross.Data Universal.U K)
    (hl : ∀ e j, ∃ L : NNReal, LipschitzWith L (rescaled (K j) (aux H e))) :
    Complete Difference (fun i : ℕ =>
      ODE.LAS (invField (rescaled (K i.unpair.2) (aux H i.unpair.1)))) := by
  have he : (fun i : ℕ =>
      ODE.LAS (invField (rescaled (K i.unpair.2) (aux H i.unpair.1)))) = Both := by
    funext i
    apply propext
    obtain ⟨L,hL⟩ := hl i.unpair.1 i.unpair.2
    rw [rescaled_las_iff hh hk hL,Both,FiniteSection]
    exact and_congr_left' ⟨fun h n => by simpa [Shift] using h (n+1) (by omega),
      fun h n _ => h (n-1)⟩
  rw [he]
  exact both_complete

theorem rescaled_family :
    ∃ H K, BandScore Shift H ∧ Cross.Classified Universal.U K ∧
      ((∀ e j, ∃ L : NNReal, LipschitzWith L (rescaled (K j) (aux H e))) →
        Complete Difference (fun i : ℕ =>
          ODE.LAS (invField (rescaled (K i.unpair.2) (aux H i.unpair.1))))) := by
  obtain ⟨H,hh⟩ := bandScore shifted_enumerable
  obtain ⟨K,hk⟩ := Cross.classified_exists Universal.enumerable
  exact ⟨H,K,hh,hk,rescaled_complete hh hk.toData⟩

end Plane.Joint
