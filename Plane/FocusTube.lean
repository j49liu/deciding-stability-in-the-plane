import Plane.FocusLocal

/-! # Propagating a holomorphic germ along a finite real trajectory -/

noncomputable section
namespace Plane.Return.Focus.Disk
open Metric Set Topology Filter
open scoped NNReal

def timeSlice (g : ℂ × ℂ → ℂ) (t : ℝ) (z : ℂ) := g (t,z)

variable {g : ℂ × ℂ → ℂ} {τ : ℝ} {x : ℂ}

lemma dist_cast (s t : ℝ) : dist (s:ℂ) (t:ℂ) = dist s t := by
  rw [dist_eq_norm,← Complex.ofReal_sub, Complex.norm_real,dist_eq_norm]

/-- A single neighborhood works for every sufficiently short subinterval. -/
lemma tube (hg : AnalyticAt ℂ g (τ,x)) :
    ∃ ε > (0:ℝ), ∃ r d L K : ℝ≥0, 0 < (d:ℝ) ∧
      ∀ a b, a ≤ b → a ∈ ball τ ε → b ∈ ball τ ε → Box (timeSlice g) a b x r d L K := by
  obtain ⟨K,S,hS,hK⟩ := hg.contDiffAt.exists_lipschitzOnWith
  obtain ⟨δ,hδ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hS hg.eventually_analyticAt)
  let r : ℝ≥0 := ⟨δ/2,by positivity⟩
  let d : ℝ≥0 := ⟨δ/4,by positivity⟩
  let L : ℝ≥0 := ⟨‖g (τ,x)‖ + (K:ℝ)*δ + 1,by positivity⟩
  have hL : 0 < (L:ℝ) := by
    change 0 < ‖g (τ,x)‖ + (K:ℝ)*δ + 1; positivity
  let ε := min δ (δ/(8*L))
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,hε,r,d,L,K,by change 0 < δ/4; positivity,fun a b hab ha hb => ?_⟩
  rw [mem_ball,Real.dist_eq,abs_lt] at ha hb
  have hδε : ε ≤ δ := min_le_left _ _
  have hlarge (t : ℝ) (ht : t ∈ Icc a b) (z : ℂ) (hz : z ∈ closedBall x (2*r:ℝ)) :
      ((t:ℂ),z) ∈ closedBall ((τ:ℂ),x) δ := by
    rw [mem_closedBall,Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [dist_cast,Real.dist_eq,abs_le]
      constructor <;> linarith [ht.1,ht.2]
    · change dist z x ≤ 2*(δ/2) at hz
      change dist z x ≤ δ
      linarith
  have hs (t : ℝ) (ht : t ∈ Icc a b) (z : ℂ) (hz : z ∈ closedBall x (r:ℝ)) :
      ((t:ℂ),z) ∈ closedBall ((τ:ℂ),x) δ :=
    hlarge t ht _ (closedBall_subset_closedBall (by linarith [r.coe_nonneg]) hz)
  have hf (t : ℝ) (ht : t ∈ Icc a b) : LipschitzOnWith K (timeSlice g t)
      (closedBall x (2*r:ℝ)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have hv := hK.dist_le_mul _ (hsub (hlarge t ht y hy)).1 _ (hsub (hlarge t ht z hz)).1
    simpa only [timeSlice,Prod.dist_eq,dist_self,max_eq_right (dist_nonneg (x := y) (y := z))]
      using hv
  refine ⟨hab,?_,by change 0 < δ/4; positivity,?_,hf,fun t ht => (hf t ht).mono
    (closedBall_subset_closedBall (by linarith [r.coe_nonneg])),?_,?_⟩
  · have he : ε * (8*L) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hd : b - a ≤ 2*ε := by linarith
    change (L:ℝ)*(b-a) ≤ δ/2-δ/4
    linarith [mul_le_mul_of_nonneg_left hd hL.le]
  · intro t ht z hz
    have hh := hs t ht z hz
    have hh' := hK.dist_le_mul _ (hsub hh).1 _ (mem_of_mem_nhds hS)
    have hdist : dist (g (t,z)) (g (τ,x)) ≤ (K:ℝ)*δ :=
      hh'.trans (mul_le_mul_of_nonneg_left hh K.coe_nonneg)
    change ‖g (t,z)‖ ≤ ‖g (τ,x)‖ + (K:ℝ)*δ + 1
    linarith [norm_sub_norm_le (g (t,z)) (g (τ,x)),
      dist_eq_norm (g (t,z)) (g (τ,x))]
  · intro z hz
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs' t ht
    have hv := hK.dist_le_mul _ (hsub (hs s hs' z hz)).1 _ (hsub (hs t ht z hz)).1
    simpa only [timeSlice,Prod.dist_eq,dist_self,dist_cast,max_eq_left (dist_nonneg (x := s) (y := t))]
      using hv
  · intro t ht z hz
    have hv : AnalyticAt ℂ g ((t:ℂ),z) := (hsub (hs t ht z hz)).2
    exact hv.comp (f := fun z : ℂ => ((t:ℂ),z)) (analyticAt_const.prod analyticAt_id)

def GermAt (F : ℝ → ℂ) (u : ℝ) : Prop :=
  ∃ q : ℂ → ℂ, AnalyticAt ℂ q (u:ℂ) ∧ ∀ᶠ y : ℝ in 𝓝[Ici 0] u, q y = F y

variable {F : ℝ → ℝ → ℂ} {u a b : ℝ} {r d L K : ℝ≥0}

theorem advance (h : Box (timeSlice g) a b x r d L K) (hu : 0 ≤ u)
    (hF : ∀ y ≥ 0, ∀ t ∈ Icc a b, HasDerivAt (F y) (timeSlice g t (F y t)) t)
    (hx : F u a ∈ ball x (d:ℝ)) (ha : GermAt (fun y => F y a) u) :
    GermAt (fun y => F y b) u := by
  obtain ⟨q,hq,he⟩ := ha
  obtain ⟨p,hp,hs⟩ := h.endpoint
  have hmem : q u ∈ ball x (d:ℝ) := by rw [he.self_of_nhdsWithin hu]; exact hx
  have ht : Tendsto (fun y : ℝ => q y) (𝓝[Ici 0] u) (𝓝 (q u)) :=
    (hq.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  refine ⟨p ∘ q,(hp _ hmem).comp hq,?_⟩
  filter_upwards [he,self_mem_nhdsWithin,ht.eventually (isOpen_ball.mem_nhds hmem)]
    with y hy hy0 hy'
  change p (q y) = F y b
  rw [hy] at hy' ⊢
  exact hs _ hy' (hF y hy0)

theorem propagate (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hF : ∀ y ≥ 0, ∀ t ∈ Icc 0 b, HasDerivAt (F y) (timeSlice g t (F y t)) t)
    (hg : ∀ t ∈ Icc 0 b, AnalyticAt ℂ g (t,F u t))
    (hs : ∀ y ≥ 0, F y 0 = y) : GermAt (fun y => F y b) u := by
  let Good (t : ℝ) := GermAt (fun y => F y t) u
  have hc : Continuous (fun t : Icc 0 b => F u t.val) :=
    continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn (F u) (Icc 0 b) from fun t ht =>
        (hF u hu t ht).continuousAt.continuousWithinAt)
  have hw (τ : Icc 0 b) : ∃ W : Set (Icc 0 b), IsOpen W ∧ τ ∈ W ∧
      ∀ a ∈ W, ∀ s ∈ W, a ≤ s → Good a → Good s := by
    obtain ⟨ε,hε,r,d,L,K,hd,hbox⟩ := tube (hg _ τ.property)
    refine ⟨{t | t.val ∈ ball τ.val ε} ∩ {t | F u t.val ∈ ball (F u τ.val) (d:ℝ)},
      (isOpen_ball.preimage continuous_subtype_val).inter (isOpen_ball.preimage hc),
      ⟨mem_ball_self hε,mem_ball_self hd⟩,fun a ha s hs has => ?_⟩
    exact advance (hbox _ _ has ha.1 hs.1) hu (fun y hy t ht =>
      hF y hy t (Icc_subset_Icc a.property.1 s.property.2 ht)) ha.2
  choose W hop hmem hstep using hw
  obtain ⟨t,h0,hm,⟨N,hN⟩,hpart⟩ := exists_monotone_Icc_subset_open_cover_Icc hb hop
    (fun x _ => mem_iUnion.mpr ⟨x,hmem x⟩)
  have hgood (n : ℕ) : Good (t n) := by
    induction n with
    | zero =>
      rw [h0]
      exact ⟨id,analyticAt_id,mem_of_superset self_mem_nhdsWithin (fun y hy => (hs y hy).symm)⟩
    | succ n ih =>
      obtain ⟨i,hi⟩ := hpart n
      have hn := hm (Nat.le_succ n)
      exact hstep i _ (hi (left_mem_Icc.mpr hn)) _ (hi (right_mem_Icc.mpr hn)) hn ih
  exact hN N le_rfl ▸ hgood N

lemma real_part {q : ℂ → ℂ} (ha : AnalyticAt ℂ q (u:ℂ)) :
    AnalyticAt ℝ (fun y : ℝ => (q y).re) u := by
  have hh : AnalyticAt ℝ q (u:ℂ) := ha.restrictScalars
  have hc : AnalyticAt ℝ Complex.ofReal u := Complex.ofRealCLM.analyticAt _
  exact (Complex.reCLM.analyticAt _).comp (hh.comp hc)

theorem extend {X : ℝ → ℝ} (h : ∀ u ≥ 0, GermAt (fun y => ↑(X y)) u) :
    ∃ Q : ℝ → ℝ, AnalyticOnNhd ℝ Q (Ici 0) ∧ ∀ u > 0, Q u = X u := by
  obtain ⟨q,hq,he⟩ := h 0 le_rfl
  let Q (y : ℝ) := if 0 ≤ y then X y else (q y).re
  refine ⟨Q,fun u hu => ?_,fun u hu => by simp [Q,hu.le]⟩
  rcases (show 0 ≤ u from hu).eq_or_lt with rfl|hu
  · apply (real_part hq).congr
    filter_upwards [eventually_nhdsWithin_iff.mp he] with y hy
    by_cases hy' : 0 ≤ y
    · simp [Q,hy',hy hy']
    · simp [Q,hy']
  · obtain ⟨p,hp,he⟩ := h u hu.le
    apply (real_part hp).congr
    filter_upwards [eventually_nhdsWithin_iff.mp he,lt_mem_nhds hu] with y hy hy'
    simp [Q,hy'.le,hy hy'.le]

end Plane.Return.Focus.Disk
