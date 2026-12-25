import Plane.Polydisk
import Plane.Cauchy

/-!
# Gevrey estimates on compact subsets of the plane

The derivative estimates near zero supply one neighborhood. At every
other point, halving an analytic radius gives a uniform Cauchy bound
throughout a smaller neighborhood on the real slice.
-/

namespace Plane.Pole
open Gevrey Metric Set Filter Topology
open scoped ContDiff

def AtPole (f : ℂ → ℂ) := ∀ σ : ℝ, 1 < σ → ∃ A r : ℝ, 0 < A ∧ 0 < r ∧
    ∀ n x, ‖x‖ < r → ‖iteratedFDeriv ℝ n f x‖ ≤ A^(n+1) * (n.factorial : ℝ)^σ

def OnCompact (f : ℂ → ℂ) := ∀ σ : ℝ, 1 < σ → ∀ K : Set ℂ, IsCompact K →
    ∃ A : ℝ, 0 < A ∧ ∀ n x, x ∈ K →
      ‖iteratedFDeriv ℝ n f x‖ ≤ A^(n+1) * (n.factorial : ℝ)^σ

variable {f : ℂ → ℂ} {g : Space → ℂ}

theorem local_slice {z : ℂ} (he : f =ᶠ[𝓝 z] g ∘ embed)
     (ha : AnalyticAt ℂ g (embed z))
    {σ : ℝ} (hσ : 1 ≤ σ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x in 𝓝 z, ∀ n,
      ‖iteratedFDeriv ℝ n f x‖ ≤ A^(n+1) * (n.factorial : ℝ)^σ := by
  let b := ‖g (embed z)‖ + 1
  have hb : 0 < b := by unfold b; positivity
  have h : ∀ᶠ w in 𝓝 (embed z), AnalyticAt ℂ g w ∧ ‖g w‖ < b :=
    ha.eventually_analyticAt.and
      (ha.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _)))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp h
  have hhalf := half_pos hr
  let a := 2 * Real.exp 1 / (r/2)
  have ha' : 0 < a := by unfold a; positivity
  refine ⟨max a b,lt_max_of_lt_left ha',?_⟩
  filter_upwards [he.eventually_nhds,
    embed.continuous.continuousAt.eventually (ball_mem_nhds (embed z) hhalf)] with x hx hx'
  have hsub : ball (embed x) (r/2) ⊆ ball (embed z) r := by
    intro y hy
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y (embed x) (embed z)]
  have hd : AnalyticOnNhd ℂ g (ball (embed x) (r/2)) := fun y hy => (hball (hsub hy)).1
  have heq : f =ᶠ[𝓝 x] g ∘ embed := hx
  intro n
  rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds]
  have hf : (n.factorial:ℝ) ≤ (n.factorial:ℝ)^σ := by
    have hn : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    simpa using Real.rpow_le_rpow_of_exponent_le hn hσ
  calc
    _ ≤ a^n * (n.factorial:ℝ) * b :=
      real_bound (w := x) norm_embed hhalf hb hd (fun _ hy => (hball (hsub hy)).2.le) n
    _ = a^n * b * (n.factorial:ℝ) := by ring
    _ ≤ max a b ^ (n+1) * (n.factorial:ℝ)^σ := by
      rw [pow_succ]
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _

theorem AtPole.onCompact (h : AtPole f)
    (he : ∀ z, z ≠ 0 → f z = g (embed z))
    (ha : ∀ z, z ≠ 0 → AnalyticAt ℂ g (embed z)) : OnCompact f := by
  intro σ hσ K hK
  let V (a : ℝ) := interior {x : ℂ | 0 < a ∧ ∀ n,
    ‖iteratedFDeriv ℝ n f x‖ ≤ a^(n+1) * (n.factorial : ℝ)^σ}
  have hcover : K ⊆ ⋃ a, V a := by
    intro z _
    apply mem_iUnion.mpr
    by_cases hz : z = 0
    · subst z
      obtain ⟨a,r,ha',hr,h'⟩ := h σ hσ
      exact ⟨a,mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds 0 hr)
        fun x hx => ⟨ha',fun n => h' n x (mem_ball_zero_iff.mp hx)⟩)⟩
    have heq : f =ᶠ[𝓝 z] g ∘ embed := (eventually_ne_nhds hz).mono fun y hy => he y hy
    obtain ⟨a,ha',h'⟩ := local_slice heq (ha z hz) hσ.le
    exact ⟨a,mem_interior_iff_mem_nhds.mpr (h'.mono fun _ hx => ⟨ha',hx⟩)⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover V (fun _ => isOpen_interior) hcover
  obtain ⟨A,hA⟩ := s.finite_toSet.bddAbove
  refine ⟨max A 1,lt_max_of_lt_right zero_lt_one,fun n x hx => ?_⟩
  obtain ⟨a,has,hxa⟩ := mem_iUnion₂.mp (hs hx)
  obtain ⟨ha',h'⟩ := interior_subset hxa
  exact (h' n).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ha'.le ((hA has).trans (le_max_left _ _)) _) (by positivity))

theorem OnCompact.add {g : ℂ → ℂ} (hf : OnCompact f) (hg : OnCompact g)
    (hf' : ContDiff ℝ ∞ f) (hg' : ContDiff ℝ ∞ g) : OnCompact (f + g) := by
  intro σ hσ K hK
  obtain ⟨a,ha,hfa⟩ := hf σ hσ K hK
  obtain ⟨b,hb,hgb⟩ := hg σ hσ K hK
  refine ⟨a+b,add_pos ha hb,fun n x hx => ?_⟩
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top (a := (n:ℕ∞)))
  rw [iteratedFDeriv_add (hf'.of_le hn) (hg'.of_le hn),Pi.add_apply]
  refine ((norm_add_le _ _).trans (add_le_add (hfa n x hx) (hgb n x hx))).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (pow_add_pow_le ha.le hb.le (Nat.succ_ne_zero _)) (by positivity)

theorem OnCompact.neg (hf : OnCompact f) : OnCompact (-f) := by
  intro σ hσ K hK
  obtain ⟨a,ha,hfa⟩ := hf σ hσ K hK
  refine ⟨a,ha,fun n x hx => ?_⟩
  rw [iteratedFDeriv_neg,Pi.neg_apply,norm_neg]
  exact hfa n x hx

theorem rotation_compact : OnCompact (fun z : ℂ => Complex.I * z) := by
  let G := fun w : Space => Complex.I * (w 0 + w 1 * Complex.I)
  have hp (i : Fin 2) (w : Space) : AnalyticAt ℂ (fun p : Space => p i) w :=
    (ContinuousLinearMap.proj i : Space →L[ℂ] ℂ).analyticAt _
  have ha (w : Space) : AnalyticAt ℂ G w :=
    analyticAt_const.mul ((hp 0 w).add ((hp 1 w).mul analyticAt_const))
  have he (z : ℂ) : Complex.I * z = G (embed z) :=
    congrArg (Complex.I * ·) (Complex.re_add_im z).symm
  refine AtPole.onCompact ?_ (fun z _ => he z) (fun z _ => ha (embed z))
  intro σ hσ
  have heq : (fun z : ℂ => Complex.I * z) =ᶠ[𝓝 0] G ∘ embed := .of_forall he
  obtain ⟨a,ha',h'⟩ := local_slice heq (ha _) hσ.le
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h'
  exact ⟨a,r,ha',hr,fun n x hx => hb (mem_ball_zero_iff.mpr hx) n⟩

end Plane.Pole
