import Plane.JointInversion
import Plane.FlowPeriodic
import Plane.ScoreLimit
import Plane.CrossData
import Plane.Orbit

/-! # Joint exterior criterion for the two indices in Appendix C -/

noncomputable section

namespace Plane.Joint
open Evolution Set Filter Real Topology Escape

def combined (K : ℝ → ℝ) (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  let s := ‖z‖^2
  let h := K s - 1
  let a := (1 + exp (4*s)*h^2)⁻¹
  (exp (-s^2) : ℂ) * ((h : ℂ) * (((1-a:ℝ) : ℂ)*G z - a*z) + exp (-8*s)*Complex.I*z)

variable {U V : ℕ → ℕ → Prop} {K : ℕ → ℝ → ℝ} {H : Formula} {e j : ℕ}
  {G : ℂ → ℂ} {f b g : Evolution ℂ}

theorem ring_invariant (hf : ODE.Realizes f (combined (K j) G)) (z : ℂ)
    (hz : K j (‖z‖ ^ 2) = 1) (t : ℝ) (ht : 0 ≤ t) : ‖f.run z t‖ = ‖z‖ := by
  let ω := exp (- (‖z‖^2)^2) * exp (-8*‖z‖^2)
  let γ (u : ℝ) := Complex.exp (((ω*u:ℝ):ℂ)*Complex.I)*z
  have hn (u : ℝ) : ‖γ u‖ = ‖z‖ := by simp only [γ,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  have hs : ODE.Solves (combined (K j) G) z γ := by
    refine ⟨by simp [γ],fun u _ => ?_⟩
    have hd := (((((hasDerivAt_id' u).const_mul ω).ofReal_comp).mul_const Complex.I).cexp).mul_const z
    convert! hd.hasDerivWithinAt using 1
    simp only [combined,hn,hz,sub_self,Complex.ofReal_zero,zero_mul,zero_add]
    simp only [γ,ω,Complex.ofReal_mul,Complex.ofReal_one]
    ring
  rw [(hf.maximal _ _ hs _ ht).2,hn]

theorem finite_of_las (hk : Cross.Data V K) (hf : ODE.Realizes f (combined (K j) G))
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
  rw [ring_invariant hf z (he.symm ▸ hK) t ht] at ht'
  nlinarith [norm_nonneg z]


/-- A positive decreasing quantity rules out visits to every compact set
if its derivative is strictly negative on the closed region in question. -/
theorem escape_of_descent (hf : f.ForwardComplete) {S : Set ℂ} (hs : IsClosed S)
    {p d : ℂ → ℝ} (hp : Continuous p) (hb : ∀ y, 0 ≤ p y)
    (hd : ∀ y t, 0 ≤ t → HasDerivWithinAt (fun s => p (f.run y s))
      (d (f.run y t)) (Ici 0) t) (hn : ∀ y ∈ S, d y < 0)
    {x : ℂ} {a : ℝ} (ha : 0 ≤ a) (he : ∀ t, a ≤ t → f.run x t ∈ S) :
    f.Escapes x ∧ ∃ L, Tendsto (fun t => p (f.run x t)) atTop (𝓝 L) := by
  have hanti : AntitoneOn (fun t => p (f.run x t)) (Ici a) := anti_ray
    (fun t ht => (hd x t (ha.trans ht)).mono (Ici_subset_Ici.mpr ha))
    (fun t ht => (hn _ (he _ ht)).le)
  obtain ⟨L,_,hl,_⟩ := anti_limit hanti (fun _ _ => hb _)
  refine ⟨⟨hf _,tendsto_atTop.mpr fun R => ?_⟩,L,hl⟩
  by_contra! hlt
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall (0:ℂ) R).exists_mapClusterPt_of_frequently
    (show ∃ᶠ t in atTop, f.run x t ∈ Metric.closedBall (0:ℂ) R from
      hlt.mono fun t ht => mem_closedBall_zero_iff.mpr ht.le)
  have hc (u : ℝ) (hu : 0 ≤ u) : p (f.run y u) = L := by
    let l := 𝓝 (f.run y u) ⊓ map (f.run x) atTop
    have : l.NeBot := hf.cluster_forward hy hu
    have ht : Tendsto p (map (f.run x) atTop) (𝓝 L) := by
      rw [Tendsto,map_map]
      exact hl
    exact tendsto_nhds_unique ((hp.tendsto _).mono_left (show l ≤ _ from inf_le_left))
      (ht.mono_left inf_le_right)
  have hzero : HasDerivWithinAt (fun t => p (f.run y t)) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0:ℝ) (Ici 0) L).congr hc (hc _ le_rfl)
  have hu := uniqueDiffOn_Ici (0:ℝ) 0 (mem_Ici.mpr le_rfl)
  have hneg := hn _ (hs.mem_of_mapClusterPt hy ((eventually_ge_atTop a).mono he))
  have hneq := (hd y 0 le_rfl).derivWithin hu
  rw [f.start,hzero.derivWithin hu] at hneq
  exact hneg.ne hneq.symm


def X (z : ℂ) := z.re ^ 2
def Y (z : ℂ) := z.im ^ 2

theorem add_xy (z : ℂ) : X z + Y z = ‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,X,Y,sq,sq]

def dx (F : ℂ → ℂ) (z : ℂ) := 2*z.re*(F z).re
def dy (F : ℂ → ℂ) (z : ℂ) := 2*z.im*(F z).im

variable {F : ℂ → ℂ} {R : ℝ}

structure Signs (F : ℂ → ℂ) (H : Formula) (e : ℕ) (R : ℝ) : Prop where
  high : ∀ z, R ≤ ‖z‖ → 1 ≤ Y z → dy F z < 0
  low : ∀ z, R ≤ ‖z‖ → Y z ≤ 1 → dx F z + dy F z < 0
  inward : ∀ z, R ≤ ‖z‖ → 16 ≤ X z → A (H e z.re z.im) z.re z.im ≤ 0 → dx F z < 0

theorem horizontal (hf : f.ForwardComplete) (ho : ODE.Realizes f F)
    (z : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => X (f.run z s)) (dx F (f.run z t)) (Ici 0) t := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t ((ho.solve z (hf _)).2 t ht)
  convert! hd.pow 2 using 1
  norm_num [dx]

theorem vertical (hf : f.ForwardComplete) (ho : ODE.Realizes f F)
    (z : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => Y (f.run z s)) (dy F (f.run z t)) (Ici 0) t := by
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t ((ho.solve z (hf _)).2 t ht)
  convert! hd.pow 2 using 1
  norm_num [dy]

theorem Signs.limits (hs : Signs F H e R) (hf : f.ForwardComplete) (ho : ODE.Realizes f F)
    {z : ℂ} (he : ∀ t, 0 ≤ t → R ≤ ‖f.run z t‖) :
    Tendsto (fun t => X (f.run z t)) atTop atTop ∧
      ∃ L, 0 < L ∧ Tendsto (fun t => |(f.run z t).im|) atTop (𝓝 L) := by
  have hc : Continuous Y := by unfold Y; fun_prop
  have hhi (a : ℝ) (ha : 0 ≤ a) : 1 ≤ Y (f.run z a) := by
    by_contra! hbad
    let S := {w : ℂ | R ≤ ‖w‖} ∩ {w | Y w ≤ 1}
    have hclosed : IsClosed S := (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le hc continuous_const)
    have hstay (t : ℝ) (ht : a ≤ t) : f.run z t ∈ S := by
      refine ⟨he _ (ha.trans ht),?_⟩
      have hb := image_le_of_deriv_right_lt_deriv_boundary
        (hc.comp_continuousOn ((ho.solve z (hf _)).2.continuousOn.mono
          (show Icc a t ⊆ Ici 0 from fun _ hu => ha.trans hu.1)))
        (fun u hu => (vertical hf ho z u (ha.trans hu.1)).mono (Ici_subset_Ici.mpr (ha.trans hu.1)))
        hbad.le (fun u => hasDerivAt_const u (1:ℝ))
        (fun u hu heq => hs.high _ (he _ (ha.trans hu.1)) heq.ge)
      exact hb (right_mem_Icc.mpr ht)
    obtain ⟨hesc,L,hL⟩ := escape_of_descent hf hclosed (p := fun z => X z + Y z)
      (d := fun z => dx F z + dy F z) (by unfold X Y; fun_prop)
      (fun z => by rw [add_xy]; positivity)
      (fun z t ht => (horizontal hf ho z t ht).add (vertical hf ho z t ht))
      (fun w hw => hs.low w hw.1 hw.2) ha hstay
    simp only [add_xy] at hL
    obtain ⟨t,h₁,h₂⟩ := ((hL.eventually (gt_mem_nhds (lt_add_one L))).and
      (hesc.2.eventually (eventually_gt_atTop (L+2)))).exists
    change ‖f.run z t‖ ^ 2 < L+1 at h₁
    nlinarith
  obtain ⟨hesc,L,hL⟩ := escape_of_descent hf
    ((isClosed_le (continuous_const (y:=R)) continuous_norm).inter
      (isClosed_le (continuous_const (y:=(1:ℝ))) hc))
    hc (fun _ => sq_nonneg _) (vertical hf ho)
    (fun w hw => hs.high w hw.1 hw.2) (le_refl 0) (fun t ht => ⟨he t ht,hhi t ht⟩)
  have hp : 1 ≤ L := ge_of_tendsto hL ((eventually_ge_atTop (0:ℝ)).mono hhi)
  refine ⟨tendsto_atTop.mpr fun M => ?_,√L,sqrt_pos.mpr (zero_lt_one.trans_le hp),
    abs_of_square_limit hL⟩
  filter_upwards [hesc.2.eventually (eventually_ge_atTop (M+L+2)),
    hL.eventually (gt_mem_nhds (lt_add_one L))] with t ht ht'
  change Y (f.run z t) < L+1 at ht'
  nlinarith [add_xy (f.run z t)]


private theorem label_exists {L : ℝ} (hl : 0 < L) (hs : sin L = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ L = π * n := by
  obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp hs
  have hp : 0 < (n : ℝ) := pos_of_mul_pos_left (hn.symm ▸ hl) pi_pos.le
  have h : 0 < n := by exact_mod_cast hp
  refine ⟨n.toNat,by omega,?_⟩
  rw [← hn,mul_comm π]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg h.le).symm


theorem Signs.visits (hs : Signs F H e R) (hf : f.ForwardComplete)
    (ho : ODE.Realizes f F) (h : BandScore U H) (hu : ∀ n, 1 ≤ n → U e n) :
    f.Visits R := by
  intro z
  by_contra! hn
  have he (t : ℝ) (ht : 0 ≤ t) := hn t ht (hf _ _ ht)
  obtain ⟨hx,L,hL,hl⟩ := hs.limits hf ho he
  let x (t : ℝ) := (f.run z t).re
  let y (t : ℝ) := (f.run z t).im
  have hsin : sin L = 0 := by
    by_contra hne
    have hp : 0 < sin L^2/2 := by positivity
    obtain ⟨a,ha⟩ := eventually_atTop.mp ((((eventually_ge_atTop (0:ℝ)).and
      (hx.eventually (eventually_ge_atTop 16))).and
      (hx.eventually (eventually_ge_atTop (2/(sin L^2/2))))).and
        ((((continuous_sin.tendsto _).comp hl).pow 2).eventually
          (Ioi_mem_nhds (half_lt_self (sq_pos_of_ne_zero hne)))))
    have ha₀ := (ha a le_rfl).1.1.1
    have hb (t : ℝ) (ht : a ≤ t) : dx F (f.run z t) ≤ 0 := by
      apply le_of_lt (hs.inward _ (he t (ha₀.trans ht)) (ha t ht).1.1.2 _)
      have h₁ : 2 ≤ x t^2 * (sin L^2/2) := (div_le_iff₀ hp).mp (ha t ht).1.2
      have h₂ : sin L^2/2 < sin |y t|^2 := (ha t ht).2
      rw [sin_abs_sq] at h₂
      change A (H e (x t) (y t)) (x t) (y t) ≤ 0
      nlinarith [A_le (h.nonneg e (x t) (y t)) (x t) (y t),
        mul_le_mul_of_nonneg_left h₂.le (sq_nonneg (x t)),sq_nonneg (sin (y t))]
    have ham := anti_ray
      (fun t ht => (horizontal hf ho z t (ha₀.trans ht)).mono (Ici_subset_Ici.mpr ha₀)) hb
    obtain ⟨t,ht,h'⟩ := ((eventually_ge_atTop a).and
      (hx.eventually (eventually_gt_atTop (X (f.run z a))))).exists
    exact not_le_of_gt h' (ham (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)
  obtain ⟨n,hn',rfl⟩ := label_exists hL hsin
  obtain ⟨η,hη,hr⟩ := h.accepted e n (hu n hn')
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((eventually_ge_atTop (0:ℝ)).and
    (Metric.tendsto_nhds.mp hl η hη))
  obtain ⟨M,hM,hM',hb⟩ := hr (max |x a| 4)
  rw [max_lt_iff] at hM
  have ha₀ := (ha a le_rfl).1
  obtain ⟨t,ht,h'⟩ := ((eventually_ge_atTop a).and
    (hx.eventually (eventually_gt_atTop (M^2)))).exists
  have hc : Continuous X := by unfold X; fun_prop
  have ha' : X (f.run z a) ≤ M^2 := by
    simpa [X,x] using pow_le_pow_left₀ (abs_nonneg (x a)) hM.1.le 2
  have hbarrier (s : ℝ) (hs' : a ≤ s) (heq : X (f.run z s) = M^2) :
      dx F (f.run z s) < 0 := by
    apply hs.inward _ (he _ (ha₀.trans hs')) (by rw [heq]; nlinarith [hM.2])
    apply le_of_lt (A_neg_of_low (h.nonneg _ _ _) _ _ _)
    have hg := hb (y s) (by simpa only [y,Real.dist_eq] using (ha s hs').2)
    change x s ^ 2 = M ^ 2 at heq
    change H e (x s) (y s) < _
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with heq|heq
    · rw [heq]; exact hg.1
    · rw [heq]; exact hg.2
  have hu' := image_le_of_deriv_right_lt_deriv_boundary
    (hc.comp_continuousOn ((ho.solve z (hf _)).2.continuousOn.mono
      (show Icc a t ⊆ Ici 0 from fun _ hu => ha₀.trans hu.1)))
    (fun u hu => (horizontal hf ho z u (ha₀.trans hu.1)).mono (Ici_subset_Ici.mpr (ha₀.trans hu.1)))
    ha' (fun u => hasDerivAt_const u (M^2))
    (fun u hu heq => hbarrier u hu.1 heq)
  exact not_le_of_gt h' (hu' (right_mem_Icc.mpr ht))

end Plane.Joint
