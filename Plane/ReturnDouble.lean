import Plane.Profile

/-!
# Multiplicity of the positive interpolation zeros

Factor out exactly one term of the infinite product, leaving a product
with a nonzero value at that node. This gives a nonzero derivative of
the base function. The second derivative of the profile is then strictly
positive even when the other square vanishes to higher order.
-/
noncomputable section
namespace Plane.Interpolation
open Filter Topology
open scoped Classical

def excludeNode (S : ℕ → Prop) (k i : ℕ) := S i ∧ i ≠ k+1

theorem factor_out (S : ℕ → Prop) (k : ℕ) (z : ℂ) :
    B S z = (1+D S k z) * B (excludeNode S k) z := by
  apply tendsto_nhds_unique (converges S z)
  refine ((converges (excludeNode S k) z).const_mul (1+D S k z)).congr' ?_
  filter_upwards [eventually_ge_atTop ({k} : Finset ℕ)] with s hs
  have hk := hs (Finset.mem_singleton_self k)
  have he : ∏ j ∈ s.erase k, (1+D (excludeNode S k) j z) =
      ∏ j ∈ s.erase k, (1+D S j z) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [D,excludeNode,(Finset.mem_erase.mp hj).1]
  rw [← Finset.mul_prod_erase s _ hk,← Finset.mul_prod_erase s (fun j => 1+D S j z) hk,he]
  simp [D,excludeNode]

theorem omitted_ne (S : ℕ → Prop) (k : ℕ) : (B (excludeNode S k) (Complex.ofReal ((k:ℝ)+1))).re ≠ 0 := by
  intro hz
  have he := real (excludeNode S k) ((k:ℝ)+1)
  rw [hz,Complex.ofReal_zero] at he
  obtain ⟨n,hn,hx⟩ := (zero_iff _ (by positivity : 0 < (k:ℝ)+1)).mp he.symm
  exact hn.2 (by exact_mod_cast hx.symm)

theorem factor_real (S : ℕ → Prop) (k : ℕ) (hk : S (k+1)) :
    (fun x : ℝ => (B S x).re) = fun x : ℝ =>
      (1-(x / ((k:ℝ)+1))^(2*(k+1))) * (B (excludeNode S k) x).re := by
  funext x
  apply Complex.ofReal_injective
  rw [real,factor_out S k,D,ite_eq_left hk,← sub_eq_add_neg]
  push_cast
  rw [real]

theorem smooth_re {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ContDiff ℝ 2 (fun x : ℝ => (f x).re) := by
  have hc : ContDiff ℂ 2 f := hf.differentiableOn.analyticOnNhd isOpen_univ |>.contDiff
  exact Complex.reCLM.contDiff.comp ((hc.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)

theorem simple_node (S : ℕ → Prop) (k : ℕ) (hk : S (k+1)) :
    deriv (fun x : ℝ => (B S x).re) ((k:ℝ)+1) ≠ 0 := by
  let x := (k:ℝ)+1
  have hx : x ≠ 0 := by unfold x; positivity
  have hd := ((((hasDerivAt_id' x).div_const x).fun_pow (2*(k+1))).const_sub (1:ℝ))
  have he := hd.mul (((smooth_re (entire (excludeNode S k))).differentiable (by norm_num) x).hasDerivAt)
  rw [factor_real _ _ hk]
  change deriv ((fun y => 1 - (y/x)^(2*(k+1))) * fun y : ℝ => (B (excludeNode S k) y).re) x ≠ 0
  rw [he.deriv]
  simp only [div_self hx,one_pow,sub_self,zero_mul,add_zero]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by positivity)
    (div_ne_zero one_ne_zero hx))) (omitted_ne _ _)


theorem B_simple {S : ℕ → Prop} {x : ℝ} (hx : 0 < x) (hz : (B S x).re = 0) :
    deriv (fun y : ℝ => (B S y).re) x ≠ 0 := by
  rw [← Complex.ofReal_eq_zero,real,zero_iff _ hx] at hz
  obtain ⟨k,hk,rfl⟩ := hz
  exact simple_node _ _ hk

private lemma derivative_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) := by
  have hh : ContDiff ℝ (1+1) f := hf
  exact hh.deriv'.differentiable (by norm_num)

private lemma product_second {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : ℝ) : deriv (deriv (f*g)) x =
      deriv (deriv f) x * g x + 2 * deriv f x * deriv g x + f x * deriv (deriv g) x := by
  have hd := hf.differentiable (by norm_num)
  have he := hg.differentiable (by norm_num)
  have ht : deriv (f*g) = deriv f * g + f * deriv g :=
    funext fun t => deriv_mul (hd t) (he t)
  have hf' := derivative_two hf
  have hg' := derivative_two hg
  rw [ht,deriv_add ((hf'.mul he) x) ((hd.mul hg') x),
    deriv_mul (hf' x) (he x),deriv_mul (hd x) (hg' x)]
  ring

private lemma square_sum {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {x : ℝ} (hf0 : f x = 0) (hg0 : g x = 0) (hne : deriv f x ≠ 0) :
    (f*f+g*g) x = 0 ∧ deriv (f*f+g*g) x = 0 ∧ 0 < deriv (deriv (f*f+g*g)) x := by
  have hd := hf.differentiable (by norm_num)
  have he := hg.differentiable (by norm_num)
  have ht : deriv (f*f+g*g) = deriv (f*f) + deriv (g*g) :=
    funext fun t => deriv_add ((hd.mul hd) t) ((he.mul he) t)
  refine ⟨by simp [hf0,hg0],?_,?_⟩
  · rw [ht,Pi.add_apply,deriv_mul (hd x) (hd x),deriv_mul (he x) (he x)]
    simp [hf0,hg0]
  · rw [ht,deriv_add (derivative_two (f := f*f) (hf.mul hf) x) (derivative_two (f := g*g) (hg.mul hg) x),
      product_second hf hf, product_second hg hg, hf0,hg0]
    nlinarith [sq_pos_of_ne_zero hne,sq_nonneg (deriv g x)]

variable {R : ℕ → ℕ → Prop} (w : Schedule R)

/-- Every positive zero of the profile is exactly double, uniformly
in the enumerable set used to choose its nodes. -/
theorem profile_double (e : ℕ) {x : ℝ} (hx : 0 < x) (hz : profile w e x = 0) :
    deriv (profile w e) x = 0 ∧ 0 < deriv (deriv (profile w e)) x := by
  let f t := (I (t:ℝ)).re
  let g (t : ℝ) := (A w ((2:ℂ)^e*t)).re
  let d (t : ℝ) := Real.exp (1-Real.exp t)
  have hf : ContDiff ℝ 2 f := smooth_re (entire Odd)
  have hg : ContDiff ℝ 2 g := by
    have ha : Differentiable ℂ (fun z : ℂ => A w (2^e*z)) :=
      (series_entire w).comp (by fun_prop : Differentiable ℂ (fun z : ℂ => 2^e*z))
    exact smooth_re ha
  have hd : ContDiff ℝ 2 d := by unfold d; fun_prop
  have hdx : 0 < d x := Real.exp_pos _
  have hp : profile w e = d * (f*f+g*g) := by
    ext t
    simp [profile,d,f,g,sq]
  have h0 : f x ^ 2 + g x ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left hdx.ne'
  have hf0 : f x = 0 := by nlinarith [sq_nonneg (g x)]
  have hg0 : g x = 0 := by nlinarith [sq_nonneg (f x)]
  have hne := B_simple (S := Odd) hx hf0
  have hs : ContDiff ℝ 2 (f*f+g*g) := (hf.mul hf).add (hg.mul hg)
  obtain ⟨hu,hv,hw⟩ := square_sum hf hg hf0 hg0 hne
  rw [hp]
  constructor
  · rw [deriv_mul (hd.differentiable (by norm_num) x) (hs.differentiable (by norm_num) x)]
    simp [hu,hv]
  · rw [product_second hd hs,hu,hv]
    simpa using mul_pos hdx hw

/-- Contact order is preserved in the radial equation. Only local
differentiability of the radius substitution is used, so the same
calculation works with inverse squared radius. -/
theorem radial_second (e : ℕ) {v v' : ℝ → ℝ} {r : ℝ}
    (hv : ∀ᶠ t in 𝓝 r, HasDerivAt v (v' t) t)
    (hv' : DifferentiableAt ℝ v' r) (hp : 0 < v r) (hz : profile w e (v r) = 0) :
    deriv (fun t => profile w e (v t) * t) r = 0 ∧
    deriv (deriv (fun t => profile w e (v t) * t)) r =
      deriv (deriv (profile w e)) (v r) * (v' r)^2 * r := by
  let f := profile w e
  have hf : ContDiff ℝ 2 f := smooth _ _
  have hd := hf.differentiable (by norm_num)
  have hder (t : ℝ) (ht : HasDerivAt v (v' t) t) :
      HasDerivAt (fun t => f (v t) * t) (deriv f (v t) * v' t * t + f (v t)) t := by
    simpa only [Function.comp_def,mul_one] using
      (((hd (v t)).hasDerivAt.comp t ht).fun_mul (hasDerivAt_id' t))
  have he : deriv (fun t => f (v t) * t) =ᶠ[𝓝 r]
      (fun t => deriv f (v t) * v' t * t + f (v t)) :=
    hv.mono fun t ht => (hder t ht).deriv
  have hz' : deriv f (v r) = 0 := (profile_double w e hp hz).1
  have h0 : f (v r) = 0 := hz
  refine ⟨by rw [(hder _ hv.self_of_nhds).deriv,hz',h0]; ring,?_⟩
  have h1 := ((derivative_two hf (v r)).hasDerivAt.comp r hv.self_of_nhds)
  have h2 := (((h1.fun_mul hv'.hasDerivAt).fun_mul (hasDerivAt_id' r))).add
    ((hd (v r)).hasDerivAt.comp r hv.self_of_nhds)
  rw [he.deriv_eq]
  convert! h2.deriv using 1
  simp only [Function.comp_apply,hz']
  ring

theorem radial_double (e : ℕ) {r : ℝ} (hr : 0 < r) (hz : profile w e (r^2) = 0) :
    deriv (fun t : ℝ => profile w e (t^2) * t) r = 0 ∧
    0 < deriv (deriv (fun t : ℝ => profile w e (t^2) * t)) r := by
  have h (t : ℝ) : HasDerivAt (fun s => s^2) (2*t) t := by
    simpa using (hasDerivAt_id' t).fun_pow 2
  obtain ⟨hv,hd⟩ := radial_second w e (v' := fun t => 2*t) (r := r)
    (.of_forall h) (by fun_prop) (by positivity) hz
  refine ⟨hv,?_⟩
  rw [hd]
  exact mul_pos (mul_pos (profile_double w e (by positivity) hz).2 (by positivity)) hr

theorem inverted_double (e : ℕ) {r : ℝ} (hr : 0 < r) (hz : profile w e (1/r^2) = 0) :
    deriv (fun t : ℝ => profile w e (1/t^2) * t) r = 0 ∧
    0 < deriv (deriv (fun t : ℝ => profile w e (1/t^2) * t)) r := by
  have h : ∀ᶠ t in 𝓝 r, HasDerivAt (fun s : ℝ => 1/s^2) (-(2*t)/(t^2)^2) t := by
    filter_upwards [lt_mem_nhds hr] with t ht
    simpa [one_div,neg_div] using! ((hasDerivAt_id' t).fun_pow 2).inv
      (by change t^2 ≠ 0; exact pow_ne_zero _ (Set.mem_Ioi.mp ht).ne')
  have hv' : DifferentiableAt ℝ (fun t : ℝ => -(2*t)/(t^2)^2) r := by
    have : r ≠ 0 := hr.ne'
    fun_prop (disch := positivity)
  obtain ⟨hv,hd⟩ := radial_second w e h hv' (by positivity) hz
  refine ⟨hv,?_⟩
  rw [hd]
  exact mul_pos (mul_pos (profile_double w e (by positivity) hz).2
    (sq_pos_of_ne_zero (div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)))) hr

end Plane.Interpolation
