import Plane.ReturnSector

/-!
# The singular departure test, necessity

A weighted comparison at negative times avoids variation of constants.
For negative transverse exponent we apply the barrier to r(w-b), where
r is x^m. Only r and rw have to tend to zero. For positive exponent
we rule out a crossing by comparing w to an increasing affine function.
-/

namespace Plane.Return.Sector
open Set Filter Topology
variable {w L f r A : ℝ → ℝ} {b β : ℝ}

private theorem upper_pos (hb : 0 < b) (hβ : 0 < β)
    (hd : ∀ᶠ t in atBot, HasDerivAt w (L t*w t + f t) t)
    (hL : Tendsto L atBot (𝓝 β)) (hf : Tendsto f atBot (𝓝 0)) :
    ∀ᶠ t in atBot, w t ≤ b := by
  let c := β*b/2
  have hc : 0 < c := by unfold c; positivity
  have hsum : Tendsto (fun t => L t*b+f t) atBot (𝓝 (β*b)) := by
    simpa using (hL.mul_const b).add hf
  obtain ⟨T,hT⟩ := eventually_atBot.mp (hd.and ((hL.eventually (lt_mem_nhds hβ)).and
    (hsum.eventually (lt_mem_nhds (show c < β*b from half_lt_self (mul_pos hβ hb))))))
  filter_upwards [eventually_le_atBot T,eventually_le_atBot (T-(w T - b + 1)/c)] with u hu hu'
  by_contra! h
  let B t := -b - c * (t-u)
  have hB (t : ℝ) : HasDerivAt B (-c) t := by
    simpa [B] using (((hasDerivAt_id' t).sub_const u).const_mul c).const_sub (-b)
  have hwa : -w u ≤ B u := by unfold B; linarith
  have hcmp := image_le_of_deriv_right_lt_deriv_boundary
    (f := -w) (f' := fun t => -(L t*w t+f t)) (a := u) (b := T) (B := B) (B' := fun _ => -c)
    (fun t ht => (hT t ht.2).1.neg.continuousAt.continuousWithinAt)
    (fun t ht => (hT t ht.2.le).1.neg.hasDerivWithinAt) hwa hB (by
      intro t ht he
      change -w t = -b - c * (t-u) at he
      obtain ⟨hL',hf'⟩ := (hT t ht.2.le).2
      change c < L t * b + f t at hf'
      have hb' : b ≤ w t := by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr ht.1)]
      exact neg_lt_neg (hf'.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left hb' hL'.le) _)))
    (right_mem_Icc.mpr hu)
  change -w T ≤ -b - c * (T-u) at hcmp
  linarith [(div_le_iff₀ hc).mp (show (w T-b+1)/c ≤ T-u by linarith)]

private theorem below_zero {v h : ℝ → ℝ} (hv : Tendsto v atBot (𝓝 0))
    (hd : ∀ᶠ t in atBot, HasDerivAt v (h t) t ∧ (0 < v t → h t < 0)) :
    ∀ᶠ t in atBot, v t ≤ 0 := by
  obtain ⟨T,hT⟩ := eventually_atBot.mp hd
  filter_upwards [eventually_le_atBot T] with t ht
  by_contra! hpos
  obtain ⟨s,hs,hs'⟩ := ((eventually_le_atBot t).and
    (hv.eventually (gt_mem_nhds (half_pos hpos)))).exists
  have he := image_le_of_deriv_right_lt_deriv_boundary
    (f := v) (f' := h) (a := s) (b := t) (B := fun _ => v t/2) (B' := fun _ => 0)
    (fun x hx => (hT x (hx.2.trans ht)).1.continuousAt.continuousWithinAt)
    (fun x hx => (hT x (hx.2.le.trans ht)).1.hasDerivWithinAt)
    (show v s ≤ v t/2 from le_of_lt hs') (fun _ => hasDerivAt_const ..)
    (fun x hx he => (hT x (hx.2.le.trans ht)).2 (he.symm ▸ half_pos hpos))
    (right_mem_Icc.mpr hs)
  exact (half_lt_self hpos).not_ge he

private theorem upper_neg (hb : 0 < b) (hβ : β < 0)
    (hd : ∀ᶠ t in atBot, HasDerivAt w (L t*w t + f t) t)
    (hL : Tendsto L atBot (𝓝 β)) (hf : Tendsto f atBot (𝓝 0))
    (hr : Tendsto r atBot (𝓝 0)) (hw : Tendsto (fun t => r t*w t) atBot (𝓝 0))
    (hdr : ∀ᶠ t in atBot, 0 < r t ∧ HasDerivAt r (r t*A t) t)
    (hA : Tendsto A atBot (𝓝 0)) : ∀ᶠ t in atBot, w t ≤ b := by
  let v t := r t * (w t-b)
  have hv : Tendsto v atBot (𝓝 0) := by
    simpa [v,mul_sub] using hw.sub (hr.mul_const b)
  have hsum : Tendsto (fun t => L t*b+f t) atBot (𝓝 (β*b)) := by
    simpa using (hL.mul_const b).add hf
  have he : Tendsto (fun t => A t + L t) atBot (𝓝 β) := by simpa using hA.add hL
  let d t := r t*A t*(w t-b)+r t*(L t*w t+f t)
  have h := below_zero (h := d) hv (by
    filter_upwards [hdr,hd,hsum.eventually (gt_mem_nhds (mul_neg_of_neg_of_pos hβ hb)),
      he.eventually (gt_mem_nhds hβ)] with t hr' hw' hl ht
    refine ⟨hr'.2.mul (hw'.sub_const b),fun hpos => ?_⟩
    have hwb : 0 < w t-b := pos_of_mul_pos_right hpos hr'.1.le
    have hneg : A t + L t < 0 := ht
    have hneg' : L t*b + f t < 0 := hl
    have h := mul_neg_of_pos_of_neg hr'.1
      (add_neg (mul_neg_of_neg_of_pos hneg hwb) hneg')
    unfold d
    linarith)
  filter_upwards [h,hdr] with t ht hr' using
    sub_nonpos.mp (nonpos_of_mul_nonpos_right ht hr'.1)


/-- For r = x^m, rw is y - ψ(x), and A = m p tends to zero.
No estimate for w itself at the initial end is required. -/
theorem strip_limit (hβ : β ≠ 0)
    (hd : ∀ᶠ t in atBot, HasDerivAt w (L t*w t + f t) t)
    (hL : Tendsto L atBot (𝓝 β)) (hf : Tendsto f atBot (𝓝 0))
    (hr : Tendsto r atBot (𝓝 0)) (hw : Tendsto (fun t => r t*w t) atBot (𝓝 0))
    (hdr : ∀ᶠ t in atBot, 0 < r t ∧ HasDerivAt r (r t*A t) t)
    (hA : Tendsto A atBot (𝓝 0)) : Tendsto w atBot (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd' : ∀ᶠ t in atBot, HasDerivAt (-w) (L t*(-w) t + (-f) t) t := by
    filter_upwards [hd] with t ht
    simpa [mul_neg,neg_add,add_comm] using ht.neg
  have hf' : Tendsto (-f) atBot (𝓝 0) := by simpa only [neg_zero] using! hf.neg
  have hw' : Tendsto (fun t => r t*(-w) t) atBot (𝓝 0) := by simpa using hw.neg
  have hb := half_pos hε
  have he : (∀ᶠ t in atBot, w t ≤ ε/2) ∧ (∀ᶠ t in atBot, (-w) t ≤ ε/2) := by
    rcases hβ.lt_or_gt with h|h
    · exact ⟨upper_neg hb h hd hL hf hr hw hdr hA,upper_neg hb h hd' hL hf' hr hw' hdr hA⟩
    · exact ⟨upper_pos hb h hd hL hf,upper_pos hb h hd' hL hf'⟩
  filter_upwards [he.1,he.2] with t ht ht'
  rw [Real.dist_eq,sub_zero,abs_lt]
  change -w t ≤ ε/2 at ht'
  constructor <;> linarith

/-- A positive branch tending to zero in negative time excludes
nonpositive logarithmic radial velocity on a whole backward tail. -/
theorem no_negative_tail {p : ℝ → ℝ} (hr : Tendsto r atBot (𝓝 0))
    (hd : ∀ᶠ t in atBot, 0 < r t ∧ HasDerivAt r (r t*p t) t) :
    ¬ ∀ᶠ t in atBot, p t ≤ 0 := by
  intro hp
  obtain ⟨T,hT⟩ := eventually_atBot.mp (hd.and hp)
  obtain ⟨s,hs,hs'⟩ := ((eventually_le_atBot T).and
    (hr.eventually (gt_mem_nhds (hT T le_rfl).1.1))).exists
  have ha : AntitoneOn r (Icc s T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · exact fun t ht => (hT t ht.2).1.2.continuousAt.continuousWithinAt
    · exact fun t ht => (hT t (interior_subset ht).2).1.2.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨⟨hpos,hder⟩,hn⟩ := hT t (interior_subset ht).2
      rw [hder.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le hn
  exact (not_le.mpr (show r s < r T from hs')) (ha (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs)

theorem necessary_sign {p B c : ℝ → ℝ} {c₀ b₀ : ℝ}
    (hr : Tendsto r atBot (𝓝 0)) (hd : ∀ᶠ t in atBot, 0 < r t ∧ HasDerivAt r (r t*p t) t)
    (hw : Tendsto w atBot (𝓝 0)) (hc : Tendsto c atBot (𝓝 c₀)) (h0 : c₀ ≠ 0)
    (hB : Tendsto B atBot (𝓝 b₀)) (m : ℕ)
    (he : ∀ᶠ t in atBot, p t = r t ^ m * (c t + w t * B t)) : 0 < c₀ := by
  by_contra! hn
  have ht : Tendsto (fun t => c t + w t * B t) atBot (𝓝 c₀) := by
    simpa using hc.add (hw.mul hB)
  apply no_negative_tail hr hd
  filter_upwards [hd,he,ht.eventually (gt_mem_nhds (hn.lt_of_ne h0))] with t h h' h''
  rw [h']
  exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h.1.le _) (le_of_lt h'')


/-- Necessity in the singular departure test with zero normal
eigenvalue. Along the alleged departure, c is the analytic unit in the
nullcline restriction p₀(x) = x^m c. Here B, U and d are respectively
the transverse difference quotients and the derivative of the nullcline,
evaluated along the trajectory. -/
theorem departure_sign {x y ψ U p c B d : ℝ → ℝ} {c₀ b₀ d₀ : ℝ} {m : ℕ}
    (hm : 0 < m) (hβ : β ≠ 0) (h0 : c₀ ≠ 0)
    (hx : Tendsto x atBot (𝓝 0)) (hy : Tendsto y atBot (𝓝 0))
    (hψ : Tendsto ψ (𝓝 0) (𝓝 0)) (hp : Tendsto p atBot (𝓝 0))
    (hU : Tendsto U atBot (𝓝 β)) (hB : Tendsto B atBot (𝓝 b₀))
    (hc : Tendsto c atBot (𝓝 c₀)) (hd : Tendsto d atBot (𝓝 d₀))
    (hdx : ∀ᶠ t in atBot, 0 < x t ∧ HasDerivAt x (x t * p t) t)
    (hdy : ∀ᶠ t in atBot, HasDerivAt y ((y t - ψ (x t)) * U t) t)
    (hdψ : ∀ᶠ t in atBot, HasDerivAt ψ (d t) (x t))
    (he : ∀ᶠ t in atBot, p t = x t ^ m * c t + (y t - ψ (x t)) * B t) :
    0 < c₀ := by
  let w t := (y t - ψ (x t))/x t^m
  let r t := x t^m
  let A t := (m:ℝ)*p t
  let L t := U t - x t*d t*B t - (m:ℝ)*p t
  let f t := -(d t*x t*c t)
  have hA : Tendsto A atBot (𝓝 0) := by simpa [A] using hp.const_mul (m:ℝ)
  have hL : Tendsto L atBot (𝓝 β) := by
    simpa [L,A] using (hU.sub ((hx.mul hd).mul hB)).sub hA
  have hf : Tendsto f atBot (𝓝 0) := by simpa [f] using ((hd.mul hx).mul hc).neg
  have hr : Tendsto r atBot (𝓝 0) := by simpa [r,zero_pow hm.ne'] using hx.pow m
  have heq : ∀ᶠ t in atBot, r t * w t = y t - ψ (x t) := by
    filter_upwards [hdx] with t ht
    exact mul_div_cancel₀ _ (pow_ne_zero _ ht.1.ne')
  have hw : Tendsto (fun t => r t*w t) atBot (𝓝 0) := by
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    simpa only [Function.comp_def,sub_zero] using hy.sub (hψ.comp hx)
  have hdr : ∀ᶠ t in atBot, 0 < r t ∧ HasDerivAt r (r t*A t) t := by
    filter_upwards [hdx] with t ht
    refine ⟨pow_pos ht.1 _,?_⟩
    convert! ht.2.pow m using 1
    have hpow : x t ^ (m-1) * x t = x t^m := by rw [← pow_succ,Nat.sub_add_cancel hm]
    unfold r A
    rw [← hpow]
    ring
  have hdw : ∀ᶠ t in atBot, HasDerivAt w (L t*w t + f t) t := by
    filter_upwards [hdx,hdy,hdψ,he] with t ht ht' hψ' he'
    exact strip hm ht.1 ht.2 ht' hψ' he'
  have hw0 := strip_limit hβ hdw hL hf hr hw hdr hA
  refine necessary_sign hx hdx hw0 hc h0 hB m ?_
  filter_upwards [he,heq] with t ht ht'
  rw [ht,← ht']
  unfold r
  ring

end Plane.Return.Sector
