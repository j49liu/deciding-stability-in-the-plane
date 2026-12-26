import Plane.JointDataBounds

/-!
# Joint control of rational samples and analytic continuations

The two indices are decoded independently. Neither projection increases
the parameter in the bound for the complex neighborhoods.
-/
noncomputable section
namespace Plane.Joint
open Approx Euler.Net Scalar.Numeric
open Return.Focus (Evaluable)

structure Ready (f : ℕ → Pt → ℝ) : Prop where
  tube : Tube D radial f
  eval : Evaluable f

namespace Ready
variable {f g : ℕ → Pt → ℝ}

theorem reindex (hf : Ready f) {j : ℕ → ℕ} (hj : Primrec j) (hl : ∀ i, j i ≤ i) :
    Ready (fun i x => f (j i) x) := by
  obtain ⟨⟨a,ha,k,hk⟩,A,hA⟩ := hf
  refine ⟨⟨fun i => a (j i),fun i => ha (j i),k,?_⟩,
    fun p => A (j p.1,p.2),hA.prim.comp ((hj.comp .fst).pair .snd),
    fun i => hA.sound (j i),fun i => hA.conv (j i)⟩
  intro c hc
  let b : Center := (j c.1,c.2)
  have hb : b ∈ domain D := hc
  have hp : 0 < scale radial b := by linarith [weight.large b hb]
  have he : scale radial b ≤ scale radial c := by
    have ht := weight.nonneg c.1 c.2.2 hc.1
    apply mul_le_mul_of_nonneg_right _ (by linarith : 0 ≤ 1 + radial c.1 c.2.2)
    exact add_le_add_left (add_le_add_right (Nat.cast_le.mpr (hl c.1)) _) _
  have hs := pow_le_pow_left₀ hp.le he k
  obtain ⟨hq,hh⟩ := hk b hb
  refine ⟨hq.trans hs,fun w hw => ?_⟩
  obtain ⟨hw',hd⟩ := hh w (hw.trans_le (inv_anti₀ (by positivity) hs))
  exact ⟨hw',hd.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))⟩

theorem num (a : ℕ) : Ready (fun _ _ => (a:ℝ)) :=
  ⟨Tube.const weight _,Evaluable.nat _⟩

theorem coord (j : Fin 2) : Ready (fun _ z => z j) :=
  ⟨Tube.coord weight _,Evaluable.coord _⟩

theorem add (hf : Ready f) (hg : Ready g) : Ready (fun e p => f e p + g e p) :=
  ⟨hf.tube.add weight hg.tube,hf.eval.add hg.eval⟩

theorem sub (hf : Ready f) (hg : Ready g) : Ready (fun e p => f e p - g e p) :=
  ⟨hf.tube.sub weight hg.tube,hf.eval.sub hg.eval⟩

theorem mul (hf : Ready f) (hg : Ready g) : Ready (fun e p => f e p * g e p) :=
  ⟨hf.tube.mul weight hg.tube,hf.eval.mul hg.eval⟩

theorem neg (hf : Ready f) : Ready (fun e p => -(f e p)) := by
  simpa using (num 0).sub hf

theorem sqr (hf : Ready f) : Ready (fun e p => (f e p)^2) := by
  simpa only [sq] using hf.mul hf

theorem inv (hf : Ready f) (hp : ∀ e p, 1 ≤ f e p) :
    Ready (fun e p => (f e p)⁻¹) := by
  refine ⟨hf.tube.inv weight ⟨0,fun c _ => ?_⟩,hf.eval.inv
    (fun e p => (zero_lt_one.trans_le (hp e p)).ne')⟩
  rw [pow_zero, inv_one]
  exact (hp _ _).trans (le_abs_self _)

theorem sin (hf : Ready f) : Ready (fun e p => Real.sin (f e p)) := by
  obtain ⟨A,hA⟩ := hf.eval
  refine ⟨hf.tube.sin weight,_,Box.sin_pr.comp hA.prim (Primrec.snd.comp .snd),?_,
    fun e i => (hA.conv e i).sin Filter.tendsto_id⟩
  intro e i n hv
  apply Box.Contains.sin _ hv
  apply hA.sound
  simp only [Box.Valid,Box.sin,Bool.and_eq_true] at hv
  exact hv.1

theorem radius : Ready (fun _ => t) := by
  have hx := Primrec.fst.comp unpack_pr
  have hy := Primrec.snd.comp unpack_pr
  refine ⟨reciprocal,Evaluable.rational (invQ_pr.comp
    (addQ_pr.comp (mulQ_pr.comp hx hx) (mulQ_pr.comp hy hy))) ?_⟩
  intro i
  simp [t,sq]

theorem apply_sine {P : ℕ → Pt → ℝ} (hp : Sine P) {X : ℕ → Pt → Pt}
    (hx : ∀ i, Ready (fun e p => X e p i)) : Ready (fun e p => P e (X e p)) := by
  induction hp with
  | const z => exact ⟨Tube.const weight _,sine_values (.const z)⟩
  | param => exact ⟨Tube.param weight,sine_values .param⟩
  | coord i => exact hx i
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | sin _ _ ih => exact ih.sin

end Ready
end Plane.Joint
