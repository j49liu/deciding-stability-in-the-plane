import Plane.RotationClock

/-! # First returns measured in angular time -/

noncomputable section
namespace Plane.Return.Rotation
open Filter Set Topology Metric Real
open Plane.Cutoff (spin spin_norm spin_return)

variable {F : ℂ → ℂ} {X : ℝ → ℂ} {z : ℂ} {r : ℝ}

def flow (h : Field F) := LocalFlow.evolution_lip h.lip h.zero

namespace LogArc
variable (u : LogArc F X z)

lemma clock_zero : u.θ.symm 0 = 0 := by rw [← u.start,u.θ.symm_apply_apply,u.start]

lemma within {t : ℝ} (ht : t ∈ Icc 0 (2*π)) : u.θ.symm t ∈ Icc 0 (4*π) :=
  ⟨u.clock_zero ▸ u.θ.symm.monotone ht.1,(u.θ.symm.monotone ht.2).trans u.bounds.2⟩

lemma reach {t : ℝ} (ht : t ∈ Icc 0 (2*π)) :
    X (u.θ.symm t) = spin (exp (u.l (u.θ.symm t))) t * z := by
  rw [u.shape _ (u.within ht),u.θ.apply_symm_apply]

include u in
lemma hits : ∃ t ∈ Icc 0 (4*π), X t = ((‖X t‖:ℝ):ℂ) := by
  obtain ⟨t,ht,heq⟩ : ∃ t ∈ Icc 0 (2*π), t+z.arg = 0 ∨ t+z.arg = 2*π := by
    rcases le_total z.arg 0 with ha|ha
    · exact ⟨-z.arg,⟨by linarith,by linarith [Complex.neg_pi_lt_arg z,pi_pos]⟩,
        .inl (by ring)⟩
    · exact ⟨2*π-z.arg,⟨by linarith [Complex.arg_le_pi z,pi_pos],by linarith⟩,.inr (by ring)⟩
  have hex : Complex.exp (t*Complex.I) * Complex.exp (z.arg*Complex.I) = 1 := by
    rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add]
    rcases heq with heq|heq <;> simp [heq,Complex.exp_two_pi_mul_I]
  refine ⟨_,u.within ht,?_⟩
  rw [u.reach ht,norm_mul,spin_norm (exp_pos _).le,spin,Complex.ofReal_mul]
  calc
    _ = ((exp (u.l (u.θ.symm t)):ℂ)*Complex.exp (t*Complex.I)) *
          ((‖z‖:ℂ)*Complex.exp (z.arg*Complex.I)) := by rw [Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by rw [mul_mul_mul_comm,hex,mul_one]

variable (v : LogArc F X (r:ℂ))

def R (t : ℝ) := exp (v.l (v.θ.symm t)) * r

lemma pos_R (hr : 0 < r) (t : ℝ) : 0 < v.R t := mul_pos (exp_pos _) hr

lemma direction {t : ℝ} (ht : t ∈ Icc 0 (2*π)) :
    X (v.θ.symm t) = spin (v.R t) t := by
  rw [v.reach ht,R,spin,spin,Complex.ofReal_mul]
  ring

lemma derivative {t : ℝ} (ht : t ∈ Icc 0 (2*π)) :
    HasDerivAt v.R (rate F t (v.R t)) t := by
  have hu := v.within ht
  have hθ := HasDerivAt.of_local_left_inverse v.θ.symm.continuous.continuousAt
    (v.angular _ hu) (v.pos _ hu).ne' (Eventually.of_forall v.θ.apply_symm_apply)
  have hd := ((v.radial _ hu).comp t hθ).exp.mul_const r
  rw [v.direction ht] at hd
  convert! hd using 1
  unfold rate
  simp only [R,Function.comp_apply]
  ring

lemma reject (hr : 0 < r) {s : ℝ} (hs : s ∈ Ioo 0 (v.θ.symm (2*π)))
    {y : ℝ} (hy : 0 < y) : X s ≠ (y:ℂ) := by
  intro he
  have hs' : v.θ s ∈ Ioo 0 (2*π) :=
    ⟨v.start ▸ v.θ.strictMono hs.1,v.θ.apply_symm_apply (2*π) ▸ v.θ.strictMono hs.2⟩
  have hh := v.direction (Ioo_subset_Icc_self hs')
  rw [v.θ.symm_apply_apply,he] at hh
  have he' := congrArg (fun z : ℂ => ‖z‖) hh
  simp only [Complex.norm_real,Real.norm_of_nonneg hy.le,spin_norm (v.pos_R hr _).le] at he'
  rw [← he',spin] at hh
  have hex : Complex.exp ((v.θ s)*Complex.I) = 1 := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hy.ne')
    rw [mul_one,← hh]
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hex
  have heq : v.θ s = (k:ℝ) * (2*π) := by
    apply Complex.ofReal_injective
    push_cast
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hk]; ring
  have hkp : 0 < k := by
    have : 0 < (k : ℝ) := pos_of_mul_pos_left (heq ▸ hs'.1) two_pi_pos.le
    exact_mod_cast this
  have h1 : (1:ℝ) ≤ ↑k := by exact_mod_cast (show 1 ≤ k by omega)
  exact not_le.mpr hs'.2 (heq ▸ le_mul_of_one_le_left two_pi_pos.le h1)

end LogArc

theorem Field.arcs (h : Field F) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ x : ℂ, 0 < ‖x‖ → ‖x‖ < δ →
      (∀ t ∈ Icc 0 (4*π), (flow h).live x t ∧ ‖(flow h).run x t‖ < ε ∧
        (flow h).run x t ≠ 0) ∧ Nonempty (LogArc F ((flow h).run x) x) := by
  have hl : Tendsto (fun z => (F z / z).im) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp h.ratio_limit
  obtain ⟨a,ha,hb⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp
      (hl.eventually (Ioo_mem_nhds (show (1/2:ℝ) < 1 by norm_num) one_lt_two)))
  obtain ⟨δ,hδ,hd⟩ := (flow h).small_for_finite_time (4*π) (lt_min hε ha)
  refine ⟨δ,hδ,fun x hx hx' => ?_⟩
  have hne (t : ℝ) (ht : t ∈ Icc 0 (4*π)) : (flow h).run x t ≠ 0 :=
    (LocalFlow.reverses_lip h.lip h.zero).nonzero (norm_pos_iff.mp hx)
      ht.1 (hd _ hx' t ht).1
  refine ⟨fun t ht => ⟨(hd x hx' t ht).1,(lt_min_iff.mp (hd _ hx' t ht).2).1,hne t ht⟩,
    log_arc h.lip.continuous ((flow h).start x)
      (fun t ht => LocalFlow.solves_lip h.lip (hd x hx' t ht).1) hne ?_⟩
  intro t ht
  exact Ioo_subset_Icc_self (hb (y := (flow h).run x t) (by rw [dist_zero_right]; exact (lt_min_iff.mp (hd x hx' t ht).2).2) (hne t ht))

end Plane.Return.Rotation
