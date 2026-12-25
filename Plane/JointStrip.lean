import Plane.JointSigns
import Plane.ScoreGAS
import Plane.CrossFamily

/-! # Exterior strips and the joint criterion in Appendix C -/

noncomputable section
namespace Plane.Joint
open Evolution Set Filter Real Topology Escape

def Zone (T : ℝ) (n : ℕ) (x y : ℝ) : Prop :=
  T ≤ x ∧ 1 ≤ 8*x*(y-π*n) ∧ y-π*n ≤ 1/(4*T)

variable {U V : ℕ → ℕ → Prop} {K : ℕ → ℝ → ℝ} {H : Formula} {e j n : ℕ}
  {F : ℂ → ℂ} {R T : ℝ} {f b g : Evolution ℂ}

theorem Zone.strip {x y : ℝ} (hz : Zone T n x y) (hT : 16 ≤ T) : Strip n x y :=
  ⟨hT.trans hz.1,hz.2.1,hz.2.2.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))⟩


theorem Near.boundary (h : Near F H e R) (hh : BandScore U H)
    (hR : 8 ≤ R) (ht : R ≤ T) (hT : 16 ≤ T)
    (hn : 1 ≤ n) (hu : ¬ U e n) {z : ℂ} (hz : Zone T n z.re z.im) :
    (z.re = T → 0 < (F z).re) ∧ (F z).im < 0 ∧
      (8*z.re*(z.im-π*n) = 1 → 0 < 8*((F z).re*(z.im-π*n)+z.re*(F z).im)) := by
  have hs := hz.strip hT
  have hband := hh.missing _ _ hu z.re z.im (hs.in_band hn)
  have hx := hs.1
  have hy := hs.height hn
  have hr := ht.trans (hz.1.trans (Complex.re_le_norm z))
  obtain ⟨c,w,hc,hw,hf⟩ := h z hr
  have hw₁ := (abs_le.mp (estimate hw).1).1
  have hw₂ := (abs_le.mp (estimate hw).2.1).1
  refine ⟨fun he => ?_,?_,fun hb => ?_⟩
  · have hd := (le_div_iff₀ (show 0 < 4*T by linarith)).mp hz.2.2
    rw [← he] at hd
    have ht' : 0 ≤ z.im-π*n := by
      exact (pos_of_mul_pos_right (zero_lt_one.trans_le hz.2.1) (by linarith : 0 ≤ 8*z.re)).le
    have hg : 16*z.re^2*(z.im-π*n)^2 ≤ 1 := by
      nlinarith only [pow_le_pow_left₀ (by positivity) hd 2]
    have ha : 1/5 < A (H e z.re z.im) z.re z.im := by
      linarith [A_lower hband hy z.re n,mul_le_mul_of_nonneg_right
        (show 256 ≤ z.re^2 by nlinarith) (sq_nonneg (z.im-π*n))]
    have h1 : 1 ≤ -1+z.re^2*A (H e z.re z.im) z.re z.im := by
      nlinarith [mul_le_mul_of_nonneg_left ha.le (sq_nonneg z.re)]
    simp [hf,aux]
    apply mul_pos hc
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ z.re*(1+z.im^2)),
      mul_nonneg (show 0 ≤ z.re by linarith) (sq_nonneg z.im)]
  · have hi := (h.signs hh hR).high z hr (by unfold Y; nlinarith)
    exact neg_of_mul_neg_right hi (by linarith)
  · obtain ⟨ha,hd⟩ := bottom_face hs hn hband hb
    have h1 : 2*z.re ≤ -1+z.re^2*A (H e z.re z.im) z.re z.im := by
      nlinarith [mul_le_mul_of_nonneg_left ha.le (sq_nonneg z.re)]
    have h2 : 8*z.re*D z.re z.im ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_right (show 16*z.re ≤ z.re^2 by nlinarith) (D_pos z.re z.im).le]
    let B := (1+z.im^2)*(-1+z.re^2*A (H e z.re z.im) z.re z.im)
    have ht' := (pos_of_mul_pos_right (zero_lt_one.trans_le hz.2.1)
      (by linarith : 0 ≤ 8*z.re)).le
    have hu' : 0 < B - 8*z.re*z.im*D z.re z.im +
        8*w.re*(z.im-π*n) + 8*z.re*w.im := by
      unfold B
      nlinarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1+z.im^2),
        mul_le_mul_of_nonneg_right h2 (show 0 ≤ z.im by linarith),
        mul_le_mul_of_nonneg_left hw₂ (show 0 ≤ z.re by linarith),
        mul_le_mul_of_nonneg_right hw₁ ht',hs.2.2,hx,hy,
        mul_le_mul_of_nonneg_right hx (sq_nonneg z.im),sq_nonneg (z.im-1)]
    have hh' := mul_pos hc hu'
    simp only [hf,aux,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_re,Complex.add_im,zero_mul,sub_zero,add_zero]
    convert! hh' using 1
    unfold B
    linear_combination c*(1+z.im^2)*(-1+z.re^2*A (H e z.re z.im) z.re z.im)*hb


private theorem right_face {f : ℝ → ℝ} {f' t a : ℝ}
    (hd : HasDerivWithinAt f f' (Ici t) t) (ha : a ≤ f t)
    (h : f t = a → 0 < f') : ∀ᶠ s in 𝓝[>] t, a ≤ f s := by
  rcases ha.lt_or_eq with ha|ha
  · exact (hd.Ioi_of_Ici.continuousWithinAt.eventually (Ioi_mem_nhds ha)).mono
      (fun _ h => le_of_lt h)
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd.Ioi_of_Ici
  filter_upwards [ht.eventually (Ioi_mem_nhds (h ha.symm)),self_mem_nhdsWithin] with s hs hst
  change 0 < slope f t s at hs
  rw [slope_def_field] at hs
  exact ha.le.trans (sub_pos.mp (by simpa using (lt_div_iff₀ (sub_pos.mpr hst)).mp hs)).le

theorem Near.invariant (h : Near F H e R) (hh : BandScore U H)
    (hR : 8 ≤ R) (ht : R ≤ T) (hT : 16 ≤ T)
    (hn : 1 ≤ n) (hu : ¬ U e n) {z : ℂ} (hz : Zone T n z.re z.im)
    {γ : ℝ → ℂ} (p : ODE.Solves F z γ) (a : ℝ) (ha : 0 ≤ a) :
    Zone T n (γ a).re (γ a).im := by
  let S := {t | Zone T n (γ t).re (γ t).im}
  have hclosed : IsClosed (S ∩ Icc 0 a) := by
    have hp : IsClosed {p : ℂ | Zone T n p.re p.im} := by
      unfold Zone
      have hd : Continuous (fun p : ℂ => p.im - π*n) := by fun_prop
      have hx : Continuous (fun p : ℂ => 8*p.re*(p.im-π*n)) := by fun_prop
      exact (isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le continuous_const hx).inter (isClosed_le hd continuous_const))
    rw [inter_comm]
    exact (p.2.continuousOn.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc hp
  have h₀ : 0 ∈ S := by simpa [S,p.1] using hz
  refine hclosed.Icc_subset_of_forall_mem_nhdsWithin h₀ ?_ (right_mem_Icc.mpr ha)
  rintro t ⟨hs,hc'⟩
  have hst : Zone T n (γ t).re (γ t).im := hs
  obtain ⟨h₁,h₂,h₃⟩ := h.boundary hh hR ht hT hn hu hst
  have hd := (p.2 t hc'.1).mono (Ici_subset_Ici.mpr hc'.1)
  have hx' : HasDerivWithinAt (fun s => (γ s).re) (F (γ t)).re (Ici t) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hd
  have hy' : HasDerivWithinAt (fun s => (γ s).im) (F (γ t)).im (Ici t) t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hd
  have hp := right_face hx' hst.1 h₁
  have hq := right_face ((hx'.const_mul 8).mul (hy'.sub_const (π*n))) hst.2.1
    (fun hb => by linarith [h₃ hb])
  have hr := right_face (hy'.sub_const (π*n)).neg (neg_le_neg hst.2.2)
    (fun _ => neg_pos.mpr h₂)
  exact (hp.and (hq.and hr)).mono (fun _ h => ⟨h.1,h.2.1,neg_le_neg_iff.mp h.2.2⟩)


theorem Near.las (h : Near F H e R) (hh : BandScore U H) (hR : 8 ≤ R)
    (hi : Inverted f b g) (ho : ODE.Realizes f F) :
    g.LAS ↔ ∀ n, 1 ≤ n → U e n := by
  refine ⟨fun hl n hn => ?_,fun he => hi.las_of_visits
    ((h.signs hh hR).visits hi.original ho hh he)⟩
  by_contra hu
  obtain ⟨L,_,he⟩ := hi.visits_of_las hl
  let T := max L (max R 16)
  have hl' : L ≤ T := le_max_left _ _
  have ht : R ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT : 16 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hp : 0 < T := by linarith
  let z : ℂ := ⟨T,π*n+1/(4*T)⟩
  have hz : Zone T n z.re z.im := by
    simp only [Zone,z,add_sub_cancel_left]
    exact ⟨le_rfl,by field_simp; norm_num,le_rfl⟩
  obtain ⟨t,ht',_,hbad⟩ := he z
  have ha := h.invariant hh hR ht hT hn hu hz (ho.solve z (hi.original _)) _ ht'
  exact hbad.not_ge (hl'.trans (ha.1.trans (Complex.re_le_norm _)))

theorem combined_las (hh : BandScore U H) (hk : Cross.Data V K)
    (hi : Inverted f b g) (ho : ODE.Realizes f (combined (K j) (aux H e))) :
    g.LAS ↔ (∀ n, 1 ≤ n → U e n) ∧ Set.Finite {n | V j n} := by
  have he (h : Set.Finite {n | V j n}) : g.LAS ↔ ∀ n, 1 ≤ n → U e n := by
    obtain ⟨a,ha⟩ := hk.tail _ h
    have hp : 8 ≤ max 8 a := le_max_left _ _
    have hr : a ≤ max 8 a := le_max_right _ _
    have hn : ∀ s : ℝ, (max 8 a)^2 ≤ s → 2 < K j s := fun s hs =>
      ha s (by nlinarith [le_abs_self s])
    exact (near_combined hp hn).las hh hp hi ho
  exact ⟨fun hl => let h := finite_of_las hk ho hi hl; ⟨(he h).mp hl,h⟩,
    fun ⟨h,h'⟩ => (he h').mpr h⟩


open Index Rates

/-- The only remaining dynamical input here is a family of complete
time-reversed inversions of the displayed vector fields. -/
theorem family :
    ∃ H K, BandScore Shift H ∧ Cross.Classified Universal.U K ∧
      ∀ f b g : ℕ → Evolution ℂ, (∀ i, Inverted (f i) (b i) (g i)) →
      (∀ i : ℕ, ODE.Realizes (f i) (combined (K i.unpair.2) (aux H i.unpair.1))) →
      Complete Difference (fun i => (g i).LAS) := by
  obtain ⟨H,hh⟩ := bandScore shifted_enumerable
  obtain ⟨K,hk⟩ := Cross.classified_exists Universal.enumerable
  refine ⟨H,K,hh,hk,fun f b g hi ho => ?_⟩
  have he : (fun i => (g i).LAS) = Both := by
    funext i
    apply propext
    rw [combined_las hh hk.toData (hi i) (ho i),Both,FiniteSection]
    exact and_congr_left' ⟨fun h n => by simpa [Shift] using h (n+1) (by omega),
      fun h n _ => h (n-1)⟩
  rw [he]
  exact both_complete

end Plane.Joint
