import Plane.WeakPrimitive

/-! # Analytic coordinate changes at a weak corner -/
noncomputable section
namespace Plane.Weak
open Filter Topology Real

def field (f : P → ℝ) (z : P) : P := (z.1 * f z,-z.2)

def change (j : ℕ) (b : ℝ → ℝ) (z : P) : P :=
  (z.1 * exp (z.1^j * b z.2),z.2)

def rate (j : ℕ) (b : ℝ → ℝ) (f : P → ℝ) (z : P) :=
  f z + z.1^j * ((j:ℝ) * b z.2 * f z - z.2 * deriv b z.2)

abbrev identity := (ContinuousLinearEquiv.refl ℝ P).toContinuousLinearMap

structure Conjugates (f g : P → ℝ) (e : OpenPartialHomeomorph P P) : Prop where
  source : (0:P) ∈ e.source
  analytic : AnalyticAt ℝ e 0
  tangent : fderiv ℝ e 0 = identity
  first : ∀ y, e (0,y) = (0,y)
  second : ∀ x, e (x,0) = (x,0)
  height : ∀ z, (e z).2 = z.2
  positive : ∀ z, 0 < (e z).1 ↔ 0 < z.1
  push : ∀ᶠ z in 𝓝 (0:P), fderiv ℝ e z (field f z) = field g (e z)

variable {j : ℕ} {b : ℝ → ℝ} {f g h : P → ℝ} {e d : OpenPartialHomeomorph P P}

theorem Conjugates.origin (he : Conjugates f g e) : e 0 = 0 := he.first 0

theorem Conjugates.inverse (he : Conjugates f g e) : AnalyticAt ℝ e.symm 0 := by
  have ha := e.analyticAt_symm' he.source he.analytic he.tangent
  rwa [he.origin] at ha

theorem Conjugates.trans (he : Conjugates f g e) (hd : Conjugates g h d) :
    Conjugates f h (e.trans d) := by
  have ht : Tendsto e (𝓝 0) (𝓝 0) := by
    simpa only [he.origin] using he.analytic.continuousAt.tendsto
  have ha : AnalyticAt ℝ d (e 0) := he.origin.symm ▸ hd.analytic
  refine ⟨⟨he.source,show e 0 ∈ d.source from he.origin.symm ▸ hd.source⟩,
    ha.comp he.analytic,?_,?_,?_,?_,?_,?_⟩
  · change fderiv ℝ (d ∘ e) 0 = _
    rw [fderiv_comp 0 ha.differentiableAt he.analytic.differentiableAt,he.origin,
      hd.tangent,he.tangent]
    rfl
  · intro y
    rw [OpenPartialHomeomorph.trans_apply,he.first,hd.first]
  · intro x
    rw [OpenPartialHomeomorph.trans_apply,he.second,hd.second]
  · intro z
    rw [OpenPartialHomeomorph.trans_apply,hd.height,he.height]
  · intro z
    exact (hd.positive _).trans (he.positive z)
  filter_upwards [he.push,ht.eventually hd.push,he.analytic.eventually_analyticAt,
    ht.eventually hd.analytic.eventually_analyticAt] with z hp hq hz hw
  change fderiv ℝ (d ∘ e) z (field f z) = _
  rw [fderiv_comp z hw.differentiableAt hz.differentiableAt,
    ContinuousLinearMap.comp_apply,hp,hq]
  rfl

theorem Conjugates.refl (hfg : f =ᶠ[𝓝 0] g) :
    Conjugates f g (OpenPartialHomeomorph.refl P) := by
  refine ⟨Set.mem_univ _,analyticAt_id,fderiv_id,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => Iff.rfl,?_⟩
  filter_upwards [hfg] with z hz
  change fderiv ℝ id z (field f z) = field g z
  rw [fderiv_id]
  exact Prod.ext (congrArg (z.1 * ·) hz) rfl

theorem change_analytic (hb : AnalyticAt ℝ b 0) (j : ℕ) : AnalyticAt ℝ (change j b) 0 :=
  (analyticAt_fst.fun_mul ((analyticAt_fst.fun_pow j).fun_mul
    (hb.comp_of_eq analyticAt_snd rfl)).rexp).prod analyticAt_snd

theorem change_deriv {z : P} (hb : DifferentiableAt ℝ b z.2) (j : ℕ) (v : P) :
    fderiv ℝ (change j b) z v =
      (v.1 * exp (z.1^j * b z.2) + z.1 * (exp (z.1^j * b z.2) *
        (z.1^j * (deriv b z.2 * v.2) + b z.2 * ((j:ℝ) * z.1^(j-1) * v.1))),v.2) := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have ht := ((hx.pow j).fun_mul (hb.hasDerivAt.comp_hasFDerivAt z hy)).exp
  have he := ((hx.fun_mul ht).prodMk hy).fderiv
  simp only [Function.comp_apply] at he
  unfold change
  rw [he]
  simp only [ContinuousLinearMap.prod_apply,add_apply,smul_apply,smul_eq_mul,nsmul_eq_mul]
  refine Prod.ext ?_ rfl
  simp
  ring

theorem change_tangent (hb : AnalyticAt ℝ b 0) (hz : b 0 = 0) (j : ℕ) :
    fderiv ℝ (change j b) 0 = identity := by
  apply ContinuousLinearMap.ext
  intro v
  rw [change_deriv (z := 0) hb.differentiableAt]
  simp [identity,hz]

theorem change_push (hb : AnalyticAt ℝ b 0) (j : ℕ) (f : P → ℝ) :
    ∀ᶠ z in 𝓝 (0:P), fderiv ℝ (change j b) z (field f z) =
      ((change j b z).1 * rate j b f z,-z.2) := by
  have ht : Tendsto (fun z : P => z.2) (𝓝 0) (𝓝 0) := continuousAt_snd.tendsto
  filter_upwards [ht.eventually hb.eventually_analyticAt] with z ha
  rw [change_deriv ha.differentiableAt]
  refine Prod.ext ?_ rfl
  cases j with
  | zero => simp [field,change,rate]; ring
  | succ n =>
    simp only [field,change,rate,Nat.add_sub_cancel,pow_succ]
    ring

end Plane.Weak
