module

public import Hilbert16.Flags.Intrinsic.Bound

@[expose] public section

/-!
# One-profile endpoint codes

The damping model uses the slots L and λL. In the decreasing additive
model, the lower action is q, the corrected upper action is
q exp L + γL, and the detuning is γ/q. Both codes have a common
smallness margin for the amplitude and initial state, independent of L.
-/
noncomputable section
namespace Plane.Uniform.Coded
open Hilbert16.Interior Hilbert16.Interior.Bridge Set Filter Topology

abbrev SourceCode {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (U : Set X) (g : X → ℝ) :=
  Code {a | a.Channels sourceRings} U g

/-- The scalar output of an actual trajectory on the unit clock. -/
def Reaches (V : ℝ → ℝ → ℝ) (b d : ℝ) :=
  (∃ y : ℝ → ℝ, y 0 = b ∧ y 1 = d ∧ ∀ t ∈ Time, HasDerivAt y (V t (y t)) t) ∧
  ∀ y : ℝ → ℝ, y 0 = b → (∀ t ∈ Time, HasDerivAt y (V t (y t)) t) → y 1 = d

/-- Analyticity along the supplied solution suffices for uniqueness
against every other differentiable solution of the same equation. -/
theorem reaches_of_valid {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {F : P × (ℝ × ℝ) → ℝ} {w : P × ℝ} (hv : w ∈ valid F) {V : ℝ → ℝ → ℝ}
    (he : ∀ t y, F (w.1,t,y) = V t y) : Reaches V w.2 (endpoint F w) := by
  have hs := solves hv
  let x := solution F w
  refine ⟨⟨x,hs.1,rfl,fun t ht => by rw [← he]; exact (hs.2 t ht).1⟩,?_⟩
  intro y hy hd
  have hx : ContinuousOn x Time := fun t ht => (hs.2 t ht).1.continuousAt.continuousWithinAt
  have hc : ContinuousOn y Time := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  let E := {s | y s = x s}
  have hcl : IsClosed (E ∩ Icc 0 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq hc hx
  suffices Icc (0:ℝ) 1 ⊆ E from this (right_mem_Icc.mpr zero_le_one)
  apply hcl.Icc_subset_of_forall_mem_nhdsWithin (show y 0 = x 0 from hy.trans hs.1.symm)
  rintro s ⟨hse,hs₀,hs₁⟩
  change y s = x s at hse
  have hst : s ∈ Time := ⟨hs₀,hs₁.le⟩
  have ha : AnalyticAt ℝ F (w.1,s,y s) := by rw [hse]; exact (hs.2 s hst).2
  have ht : ContinuousAt (fun t => (w.1,t,y t)) s :=
    continuousAt_const.prodMk (continuousAt_id.prodMk (hd s hst).continuousAt)
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp
    (ht.tendsto.eventually ha.eventually_analyticAt)
  have hm : Ioo s (min 1 (s+δ)) ∈ 𝓝[>] s :=
    Ioo_mem_nhdsGT (lt_min hs₁ (lt_add_of_pos_right _ hδ))
  refine Filter.mem_of_superset hm ?_
  intro t h
  have sub : Icc s t ⊆ Time := Icc_subset_Icc hs₀ ((lt_min_iff.mp h.2).1.le)
  have hu : ∀ u ∈ Icc s t, Dulac.GermFlow.Solution (lift F) w.1 (fun i => (i,y i)) u := by
    intro u hu
    have ha' : AnalyticAt ℝ F (w.1,u,y u) := hnear (y := u) (by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
      linarith [(lt_min_iff.mp h.2).2,hu.2])
    have hder := hd u (sub hu)
    rw [← he] at hder
    exact ⟨(hasDerivAt_id' u).prodMk hder,analyticAt_const.prod ha'⟩
  have hu' := Dulac.GermFlow.Solution.unique hu (fun u hh => hs.lifted u (sub hh))
    (Prod.ext rfl hse)
  exact congrArg Prod.snd (hu' (right_mem_Icc.mpr h.1.le))


def single (f : ℝ × ℝ → ℝ) (r : ℚ) (hr : 0 < r) : Box ℝ 1 where
  layers := ⟨fun _ => false,fun _ => (r:ℝ),fun _ => by exact_mod_cast hr⟩
  weighted := false
  start := false
  lam := 1
  pos := zero_lt_one
  f w := f (w.2.1 0,w.2.2)

theorem single_analytic {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (r : ℚ) (hr : 0 < r) : AnalyticAt ℝ (single f r hr).f (0,0,0) := by
  have h₁ : AnalyticAt ℝ (fun w : KernelArg ℝ 1 => w.2.1 0) (0,0,0) :=
    analyticAt_pi_iff.mp (analyticAt_fst.comp analyticAt_snd) 0
  exact hf.comp_of_eq (h₁.prod (analyticAt_snd.comp analyticAt_snd)) rfl

theorem single_listed (f : ℝ × ℝ → ℝ) (r : ℚ) (hr : 0 < r) :
    listed (single f r hr).layers := fun _ => ⟨r,rfl⟩

def dampedModel (f : ℝ × ℝ → ℝ) : Damped ℝ 1 :=
  ⟨single f 1 zero_lt_one,fun _ => 1⟩

def dampedInput (b c lam L : ℝ) : Damped.Independent ℝ 1 × ℝ :=
  ((0,fun _ => c,L,lam*L),b)

def damped (f : ℝ × ℝ → ℝ) (b c lam L : ℝ) :=
  endpoint (dampedModel f).F (dampedInput b c lam L)

def dampedVelocity (f : ℝ × ℝ → ℝ) (c lam L t y : ℝ) :=
  -(lam*L)*y + L*(f (c*Real.exp (-L*(1-t)),y) - f (0,y))

theorem damped_field (f : ℝ × ℝ → ℝ) (b c lam L t y : ℝ) :
    (dampedModel f).F ((dampedInput b c lam L).1,t,y) = dampedVelocity f c lam L t y := by
  simp [dampedVelocity,dampedInput,dampedModel,Damped.F,Damped.model,Damped.encode,single,
    Model.field,Model.tensor,Model.reset,Box.drop,Profile.val,layer,side]

theorem damped_spec {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b c lam : ℝ, |b| < ε → |c| < ε → 0 < lam →
      SourceCode (Ioi 0) (damped f b c lam) ∧
      ∀ L : ℝ, 0 < L → Reaches (dampedVelocity f c lam L) b (damped f b c lam L) := by
  have hr : ordinary (dampedModel f).toBox :=
    ⟨single_listed f 1 zero_lt_one,1,by simp [dampedModel,single]⟩
  obtain ⟨O,K,ρ,A,hO,_,hc⟩ := supply_source.root (pack ℝ) (dampedModel f) (p := 0)
    rfl hr (single_analytic hf 1 zero_lt_one) analyticAt_const zero_lt_one
  refine ⟨A.cap,A.pos,fun b c lam hb ha hgain => ?_⟩
  have hamp : ‖(fun _ : Fin 1 => c)‖ < A.cap :=
    (pi_norm_lt_iff A.pos).mpr fun _ => ha
  have hmem (L : ℝ) (hL : 0 < L) :
      dampedInput b c lam L ∈ (A.domain Hilbert16.Domain.whole).U := by
    apply (A.mem_domain _ _).mpr
    refine ⟨(Model.mem_domain O A.pos _).mpr ?_,mem_univ _⟩
    refine ⟨hO,hamp,hL,mul_pos hgain hL,?_,?_,?_,hb⟩
    · change |(1:ℝ)| < 2
      norm_num
    all_goals change |(0:ℝ)| < A.cap; simpa using A.pos
  constructor
  · have hi : Code {a | a.Channels sourceRings} (Ioi 0) (dampedInput b c lam) :=
      ((Code.const (0:ℝ)).pair ((Code.const (fun _ : Fin 1 => c)).pair
        (Code.var.pair ((Code.const lam).mul Code.var)))).pair (Code.const b)
    exact hc.comp hi hmem
  intro L hL
  have hv : dampedInput b c lam L ∈ valid (dampedModel f).F :=
    (dampedModel f).encoded_valid (A.solves (Model.domain_sub O A.subset A.pos
      ((A.mem_domain _ _).mp (hmem L hL)).1))
  exact reaches_of_valid hv (damped_field f b c lam L)


def clockData (q γ L : ℝ) : Additive.Params := (q,q*Real.exp L + γ*L,γ/q)

theorem decreasing_clock {q γ L : ℝ} (hq : 0 < q) (hd : |γ/q| < 1/2) (hL : 0 < L) :
    q < q*Real.exp L + γ*L ∧ Additive.span (clockData q γ L) = L := by
  have h : -(1/2:ℝ) < γ/q := (abs_lt.mp hd).1
  have hs : L ∈ Additive.branch := lt_trans Additive.zero_mem hL
  have he : Additive.advance (γ/q) L = (q*Real.exp L + γ*L)/q := by
    unfold Additive.advance
    field_simp
  have hu := Additive.advance_mono h Additive.zero_mem hs hL
  rw [he] at hu
  refine ⟨(one_lt_div hq).mp (by simpa [Additive.advance] using hu),?_⟩
  exact Additive.agrees h hs he

def decreasingModel (f : ℝ × ℝ → ℝ) (r : ℚ) (hr : 0 < r) :=
  (Additive.kernel (single f r hr).layers false).field (single f r hr).f

def decreasingInput (b c q γ L : ℝ) : Additive.Input ℝ 1 × ℝ :=
  ((0,fun _ => c,clockData q γ L),b)

def decreasing (f : ℝ × ℝ → ℝ) (r : ℚ) (hr : 0 < r) (b c q γ L : ℝ) :=
  endpoint (decreasingModel f r hr) (decreasingInput b c q γ L)

def decreasingVelocity (f : ℝ × ℝ → ℝ) (r : ℚ) (c q γ L t y : ℝ) :=
  -L * (f (c*Real.exp (-((r:ℝ)*L)*(1-t)),y) - f (0,y)) -
    L * (q*Real.exp (L*(1-t)) + γ) * y

theorem decreasing_field (f : ℝ × ℝ → ℝ) (r : ℚ) (hr : 0 < r) (b c : ℝ)
    {q γ L : ℝ} (hq : 0 < q) (hd : |γ/q| < 1/2) (hL : 0 < L) (t y : ℝ) :
    decreasingModel f r hr ((decreasingInput b c q γ L).1,t,y) =
      decreasingVelocity f r c q γ L t y := by
  simp only [decreasingVelocity,decreasingModel,decreasingInput,Residual.field,Additive.kernel,
    Additive.slope,Additive.point,(decreasing_clock hq hd hL).2,Additive.rescale,
    single,Profile.val,layer,side,Bool.false_eq_true,ite_false,ite_true,Pi.zero_apply]
  simp [Additive.lower,Additive.delta,clockData,div_mul_cancel₀ _ hq.ne']

theorem decreasing_spec {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (r : ℚ) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℝ, 0 ≤ N ∧ ∀ b c q γ : ℝ, |b| < ε → |c| < ε → N < q → |γ/q| < ε →
      SourceCode (Ioi 0) (decreasing f r hr b c q γ) ∧
      ∀ L : ℝ, 0 < L → Reaches (decreasingVelocity f r c q γ L) b (decreasing f r hr b c q γ L) := by
  obtain ⟨O,K,ρ,A,hO,_,hc⟩ := supply_source.large (pack ℝ) (single f r hr) false (p := 0)
    (single_listed f r hr) (single_analytic hf r hr)
  refine ⟨min A.width (min A.amplitude A.G.cap),lt_min A.pos (lt_min A.positive A.G.pos),
    A.low,A.nonneg,fun b c q γ hb ha hq hd => ?_⟩
  have hp := A.nonneg.trans_lt hq
  have hu := (lt_min_iff.mp hd).1
  have hd' := hu.trans_le A.small
  have hamp : ‖(fun _ : Fin 1 => c)‖ < A.amplitude :=
    (pi_norm_lt_iff A.positive).mpr fun _ => (lt_min_iff.mp (lt_min_iff.mp ha).2).1
  have hz : |b| < A.G.cap := (lt_min_iff.mp (lt_min_iff.mp hb).2).2
  have hclock (L : ℝ) (hL : 0 < L) :
      clockData q γ L ∈ (Additive.domain A.low A.width).U :=
    (Additive.mem_domain _ _ A.pos.le).mpr ⟨hq,(decreasing_clock hp hd' hL).1,hu⟩
  constructor
  · have hi : Code {a | a.Channels sourceRings} (Ioi 0) (decreasingInput b c q γ) :=
      ((Code.const (0:ℝ)).pair ((Code.const (fun _ : Fin 1 => c)).pair
        ((Code.const q).pair ((((Code.const q).mul Code.var.exp).add
          ((Code.const γ).mul Code.var)).pair (Code.const (γ/q)))))).pair (Code.const b)
    exact hc.comp hi fun L hL => (Additive.mem_inputBox O A.positive A.G.pos _).mpr
      ⟨hO,hamp,hclock L hL,hz⟩
  intro L hL
  have hv : decreasingInput b c q γ L ∈ valid (decreasingModel f r hr) :=
    (Additive.solve _ false A.G (w := (decreasingInput b c q γ L).1)
      (Additive.corner A.nonneg A.pos.le A.small (hclock L hL)) (A.subset hO) hamp.le hz.le).1
  exact reaches_of_valid hv (decreasing_field f r hr b c hp hd' hL)


/-- The physical hyperbolic input is ξ, the entering x coordinate. -/
def dampedExit (f : ℝ × ℝ → ℝ) (b c lam ξ : ℝ) :=
  damped f b c lam (Real.log (c/ξ))

theorem damped_exit {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b c lam : ℝ, |b| < ε → c ∈ Ioo 0 ε → 0 < lam →
      SourceCode (Ioo 0 c) (dampedExit f b c lam) ∧
      ∀ ξ ∈ Ioo 0 c, Reaches (dampedVelocity f c lam (Real.log (c/ξ))) b
        (dampedExit f b c lam ξ) := by
  obtain ⟨ε,hε,hs⟩ := damped_spec hf
  refine ⟨ε,hε,fun b c lam hb hc hp => ?_⟩
  obtain ⟨hd,ht⟩ := hs b c lam hb ((abs_of_pos hc.1).trans_lt hc.2) hp
  have hl (ξ : ℝ) (hξ : ξ ∈ Ioo 0 c) := Real.log_pos ((one_lt_div hξ.1).mpr hξ.2)
  have hlog : SourceCode (Ioo 0 c) (fun ξ => Real.log (c/ξ)) :=
    ((Code.const c).div Code.var (fun _ hx => hx.1.ne')).log (fun _ hx => div_pos hc.1 hx.1)
  exact ⟨hd.comp hlog hl,fun ξ hξ => ht _ (hl ξ hξ)⟩

/-- The term remaining after normalizing the saddle-node clock. -/
def residual (R : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := p.1 * R p * p.2

def actionVelocity (R : ℝ × ℝ → ℝ) (r : ℚ) (q γ L t y : ℝ) :=
  let v := q * Real.exp (L*(1-t))
  let X := v ^ (-(r:ℝ))
  (-L) * (v + γ) * y - L * X * R (X,y) * y

theorem action_velocity_eq (R : ℝ × ℝ → ℝ) (r : ℚ) {q : ℝ} (hq : 0 < q) (γ L : ℝ) :
    decreasingVelocity (residual R) r (q ^ (-(r:ℝ))) q γ L = actionVelocity R r q γ L := by
  funext t y
  have he : (q * Real.exp (L*(1-t))) ^ (-(r:ℝ)) =
      q ^ (-(r:ℝ)) * Real.exp (-((r:ℝ)*L)*(1-t)) := by
    rw [Real.rpow_def_of_pos (mul_pos hq (Real.exp_pos _)),Real.rpow_def_of_pos hq,
      Real.log_mul hq.ne' (Real.exp_pos _).ne',Real.log_exp,← Real.exp_add]
    congr 1
    ring
  simp only [actionVelocity,decreasingVelocity,residual,he]
  ring

/-- The corrected upper argument is v + γ log(v/q), where v is
the entering action. The amplitude is the fixed number q^(-r). -/
def decreasingExit (R : ℝ × ℝ → ℝ) (r : ℚ) (hr : 0 < r) (b q γ v : ℝ) :=
  decreasing (residual R) r hr b (q ^ (-(r:ℝ))) q γ (Real.log (v/q))

theorem decreasing_exit {R : ℝ × ℝ → ℝ} (hR : AnalyticAt ℝ R 0)
    (r : ℚ) (hr : 0 < r) (γ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ q in atTop, 0 < q ∧ ∀ b : ℝ, |b| < ε →
      SourceCode (Ioi q) (decreasingExit R r hr b q γ) ∧
      ∀ v ∈ Ioi q, Reaches (actionVelocity R r q γ (Real.log (v/q))) b
        (decreasingExit R r hr b q γ v) := by
  have hf : AnalyticAt ℝ (residual R) 0 := (analyticAt_fst.mul hR).mul analyticAt_snd
  obtain ⟨ε,hε,N,hN,hs⟩ := decreasing_spec hf r hr
  refine ⟨ε,hε,?_⟩
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hu := (tendsto_rpow_neg_atTop hr').abs
  have hv := (tendsto_const_nhds.div_atTop tendsto_id (a := γ) (𝕜 := ℝ)).abs
  filter_upwards [eventually_gt_atTop N,hu.eventually (gt_mem_nhds (by simpa using hε)),
    hv.eventually (gt_mem_nhds (by simpa using hε))] with q hq ha hd
  have hp := hN.trans_lt hq
  refine ⟨hp,fun b hb => ?_⟩
  obtain ⟨hc,ht⟩ := hs _ _ _ _ hb ha hq hd
  have hl (v : ℝ) (h : v ∈ Ioi q) := Real.log_pos ((one_lt_div hp).mpr h)
  have hlog : SourceCode (Ioi q) (fun v => Real.log (v/q)) :=
    (Code.var.div (Code.const q) (fun _ _ => hp.ne')).log fun _ h => div_pos (hp.trans h) hp
  refine ⟨hc.comp hlog hl,fun v h => ?_⟩
  rw [← action_velocity_eq R r hp]
  exact ht _ (hl v h)


/-- Substituting v = h(x)/x^k requires no supplied radius of convergence. -/
theorem action_substitution {h g : ℝ → ℝ} {q : ℝ} {k : ℕ} (hk : 0 < k)
    (hh : AnalyticAt ℝ h 0) (hp : 0 < h 0) (hg : SourceCode (Ioi q) g) :
    ∃ a : ℝ, 0 < a ∧ (∀ x ∈ Ioo 0 a, q < h x / x^k) ∧
      SourceCode (Ioo 0 a) (fun x => g (h x / x^k)) := by
  have ht : ContinuousAt (fun x : ℝ => q*x^k) 0 := by fun_prop
  have ha := ht.eventually_lt hh.continuousAt (by simpa [zero_pow hk.ne'] using hp)
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp (hh.eventually_analyticAt.and ha)
  have hw : 0 < δ/2 := half_pos hδ
  have hx (x : ℝ) (h : x ∈ Icc 0 (δ/2)) : dist x 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg h.1]
    exact h.2.trans_lt (half_lt_self hδ)
  have hcode : SourceCode (Ioo 0 (δ/2)) h := by
    apply Code.compact isOpen_Ioo
    · rw [closure_Ioo hw.ne]
      exact isCompact_Icc
    rw [closure_Ioo hw.ne]
    exact fun x h => (hnear (hx x h)).1
  have hlt (x : ℝ) (h : x ∈ Ioo 0 (δ/2)) :=
    (lt_div_iff₀ (pow_pos h.1 k)).mpr (hnear (hx x (Ioo_subset_Icc_self h))).2
  exact ⟨_,hw,hlt,hg.comp (hcode.div (Code.var.pow k) (fun _ h =>
    (pow_pos h.1 k).ne')) hlt⟩

theorem decreasing_germ {R : ℝ × ℝ → ℝ} (hR : AnalyticAt ℝ R 0)
    {h : ℝ → ℝ} (hh : AnalyticAt ℝ h 0) (hp : 0 < h 0)
    {k : ℕ} (hk : 0 < k) (γ : ℝ) :
    let r := (k : ℚ)⁻¹
    let hr : 0 < r := inv_pos.mpr (by exact_mod_cast hk)
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ q in atTop, 0 < q ∧ ∀ b : ℝ, |b| < ε →
      ∃ a : ℝ, 0 < a ∧ SourceCode (Ioo 0 a) (fun x => decreasingExit R r hr b q γ (h x / x^k)) ∧
      ∀ x ∈ Ioo 0 a, q < h x / x^k ∧
        Reaches (actionVelocity R r q γ (Real.log ((h x / x^k) / q))) b
          (decreasingExit R r hr b q γ (h x / x^k)) := by
  intro r hr
  obtain ⟨ε,hε,hu⟩ := decreasing_exit hR r hr γ
  refine ⟨ε,hε,?_⟩
  filter_upwards [hu] with q hq
  refine ⟨hq.1,fun b hb => ?_⟩
  obtain ⟨hg,hs⟩ := hq.2 b hb
  obtain ⟨a,ha,ht,hc⟩ := action_substitution hk hh hp hg
  exact ⟨a,ha,hc,fun x hx => ⟨ht x hx,hs _ (ht x hx)⟩⟩

end Plane.Uniform.Coded

#print axioms Plane.Uniform.Coded.reaches_of_valid
#print axioms Plane.Uniform.Coded.damped_exit
#print axioms Plane.Uniform.Coded.decreasing_exit
#print axioms Plane.Uniform.Coded.decreasing_germ
