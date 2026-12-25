import Plane.FlowInversion

/-!
# Time reversal through inversion for vector fields

The flow formula follows by differentiating along a trajectory and applying
ODE uniqueness. In particular it need not be assumed in the dynamical
equivalences when working with Lipschitz vector fields.
-/

open Set Filter Metric Topology EuclideanGeometry

namespace Plane.Evolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f b g : Evolution E}

theorem invPoint_def (x : E) : invPoint x = (‖x‖ ^ 2)⁻¹ • x := by
  simp [invPoint, inversion, dist_zero_right]

noncomputable def invField (X : E → E) (w : E) :=
  (2 * inner ℝ w (X (invPoint w))) • w - ‖w‖^2 • X (invPoint w)

@[simp] theorem invField_zero (X : E → E) : invField X 0 = 0 := by
  simp [invField]

theorem invField_radial (X : E → E) (w : E) :
    inner ℝ w (invField X w) = ‖w‖ ^ 4 * inner ℝ (invPoint w) (X (invPoint w)) := by
  rw [invField,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,invPoint_def,real_inner_smul_left]
  by_cases h : w = 0
  · simp [h]
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr h
  field_simp
  ring

theorem invField_inward {X : E → E} {c : ℝ}
    (h : ∀ z, ‖z‖ ≤ 1 → inner ℝ z (X z) ≤ -c * ‖z‖^2)
    {w : E} (hw : 1 ≤ ‖w‖) :
    inner ℝ w (invField X w) ≤ -c * ‖w‖^2 := by
  have hw' : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw
  have ht : ‖invPoint w‖ ≤ 1 := by
    rw [invPoint_norm]
    exact inv_le_one_of_one_le₀ hw
  rw [invField_radial]
  refine le_trans (mul_le_mul_of_nonneg_left (h _ ht) (by positivity : 0 ≤ ‖w‖^4)) ?_
  rw [invPoint_norm]
  field_simp
  exact le_of_eq (by ring)

theorem invPoint_hasDerivAt {X : E → E} {γ : ℝ → E} {t : ℝ}
    (hγ : HasDerivAt γ (- X (γ t)) t) (hn : γ t ≠ 0) :
    HasDerivAt (fun s => invPoint (γ s)) (invField X (invPoint (γ t))) t := by
  have h := (hγ.norm_sq.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).smul hγ
  simp only [invPoint_def] at *
  convert h using 1
  rw [invField, ← invPoint_def, invPoint_twice, invPoint_norm,
    invPoint_def, real_inner_smul_left, inner_neg_right, smul_smul]
  rw [smul_neg,sub_eq_add_neg,add_comm,inv_pow]
  congr 2
  ring

/-- The forward orbits solve an autonomous ODE. -/
def Solves (f : Evolution E) (X : E → E) : Prop :=
  ∀ x t, 0 ≤ t → f.live x t → HasDerivAt (f.run x) (X (f.run x t)) t

theorem Inverted.of_field {X : E → E} {K : NNReal}
    (hr : Reverses f b) (hc : f.ForwardComplete)
    (hb : b.ForwardComplete) (hg : g.ForwardComplete)
    (hb' : b.Solves (fun x => -X x)) (hg' : g.Solves (invField X))
    (hl : LipschitzWith K (invField X)) :
    Inverted f b g := by
  refine ⟨hr,hc,hb,hg,?_⟩
  intro x T hT
  by_cases hx : x = 0
  · simp [hx, b.fixed _ hT, g.fixed _ hT, invPoint_def]
  have hG (t : ℝ) (ht : 0 ≤ t) := hg' (invPoint x) t ht (hg _ _ ht)
  have hB (t : ℝ) (ht : 0 ≤ t) := invPoint_hasDerivAt (X := X)
    (hb' x t ht (hb _ _ ht)) (hr.symm.nonzero hx ht (hb _ _ ht))
  exact ODE_solution_unique (v := fun _ => invField X) (a := 0) (b := T)
    (f := g.run (invPoint x)) (g := fun t => invPoint (b.run x t)) (fun _ => hl)
    (fun t ht => (hG t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hG t ht.1).hasDerivWithinAt)
    (fun t ht => (hB t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hB t ht.1).hasDerivWithinAt)
    (by simp [b.start, g.start]) ⟨hT,le_rfl⟩


/-- A trajectory cannot cross an annulus on which the radial derivative
is nonpositive. The proof starts at the last visit to the closed disk. -/
theorem Solves.invariant_ball {Y : E → E} {r : ℝ} (h : g.Solves Y)
    (hi : ∀ z, r ≤ ‖z‖ → inner ℝ z (Y z) ≤ 0)
    {x : E} (hx : ‖x‖ ≤ r) {T : ℝ} (hT : 0 ≤ T) (hl : g.live x T) :
    ‖g.run x T‖ ≤ r := by
  let K := Icc (0 : ℝ) T ∩ (fun t => ‖g.run x t‖) ⁻¹' Iic r
  have hK : IsCompact K :=
    isCompact_Icc.of_isClosed_subset
      ((continuous_run hl).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨s,hs,hmax⟩ := hK.exists_isGreatest
    ⟨0,⟨le_rfl,hT⟩,show ‖g.run x 0‖ ≤ r by simpa only [g.start]⟩
  have hsub : Icc s T ⊆ Icc (0 : ℝ) T := Icc_subset_Icc hs.1.1 le_rfl
  have hd (t : ℝ) (ht : t ∈ interior (Icc s T)) :=
    (h x t (hsub (interior_subset ht)).1 (live_mono hl (hsub (interior_subset ht)))).norm_sq
  have hanti : AntitoneOn (fun t => ‖g.run x t‖^2) (Icc s T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (((continuous_run hl).mono hsub).norm.pow 2)
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    intro t ht
    change deriv (fun s => ‖g.run x s‖^2) t ≤ 0
    rw [(hd t ht).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    apply hi
    by_contra! hlt
    have hts := hmax (show t ∈ K from ⟨hsub (interior_subset ht), hlt.le⟩)
    rw [interior_Icc] at ht
    exact not_le_of_gt ht.1 hts
  have hle := hanti (left_mem_Icc.mpr hs.1.2) (right_mem_Icc.mpr hs.1.2) hs.1.2
  have hs' : ‖g.run x s‖ ≤ r := hs.2
  nlinarith [norm_nonneg (g.run x s)]

theorem Inverted.unit_disk {X : E → E} {c : ℝ} (h : Inverted f b g)
    (he : ∀ x, x ≠ 0 → b.Escapes x)
    (hg : g.Solves (invField X)) (hc : 0 < c)
    (hi : ∀ z, ‖z‖ ≤ 1 → inner ℝ z (X z) ≤ -c * ‖z‖^2) :
    (∀ x, ‖x‖ ≤ 1 → ∀ t, 0 ≤ t → ‖g.run x t‖ ≤ 1) ∧
    (∀ x, ∀ᶠ t in atTop, ‖g.run x t‖ < 1) := by
  constructor
  · intro x hx t ht
    exact hg.invariant_ball (fun _ hw => (invField_inward hi hw).trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)))
      hx ht (h.inverted _ _ ht)
  · intro x
    simpa only [dist_zero_right] using
      Metric.tendsto_nhds.mp (h.attracted_all he x).2 1 zero_lt_one

theorem Inverted.open_homoclinic (h : Inverted f b g)
    (he : ∀ x, x ≠ 0 → b.Escapes x)
    {U : Set E} (ho : IsOpen U) (hne : U.Nonempty) (hz : 0 ∉ U)
    (hes : ∀ x ∈ U, f.Escapes x) :
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, g.Homoclinic x := by
  refine ⟨invPoint ⁻¹' U,?_,?_,?_⟩
  · refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have h0 : x ≠ 0 := by
      intro heq
      apply hz
      simpa [heq,invPoint_def] using (show invPoint x ∈ U from hx)
    have hc : ContinuousAt invPoint x :=
      continuousAt_const.inversion continuousAt_const continuousAt_id h0
    exact hc.preimage_mem_nhds (ho.mem_nhds hx)
  · obtain ⟨x,hx⟩ := hne
    exact ⟨invPoint x, by simpa using hx⟩
  · intro x hx
    have h0 : invPoint x ≠ 0 := fun h0 => hz (h0 ▸ (show invPoint x ∈ U from hx))
    simpa using h.homoclinic h0 (hes _ hx) (he _ h0)


/-- The converse to the homoclinic obstruction identifies the pointwise
decision problem without assuming a computable choice of orbit. -/
theorem Inverted.homoclinic_iff (h : Inverted f b g)
    {x : E} (hx : x ≠ 0) (he : b.Escapes x) :
    g.Homoclinic (invPoint x) ↔ f.Escapes x := by
  refine ⟨?_,fun hf => h.homoclinic hx hf he⟩
  rintro ⟨_,_,y,h0,hy,hflow⟩
  have hy' (t : ℝ) (ht : 0 ≤ t) : invPoint (y t) = f.run x t := by
    have hyt := (hflow 0 t le_rfl ht).2
    rw [sub_zero,h0] at hyt
    have hb := h.formula (invPoint (y t)) t ht
    rw [invPoint_twice,hyt] at hb
    have hbeq : x = b.run (invPoint (y t)) t := by
      simpa only [invPoint_twice] using congrArg invPoint hb
    rw [hbeq, (h.reverse.backward _ _ ht (h.backward _ _ ht)).2]
  have hy0 : Tendsto y atTop (𝓝[≠] (0 : E)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hy,(eventually_ge_atTop (0 : ℝ)).mono ?_⟩
    intro t ht
    apply mt invPoint_zero_iff.mpr
    rw [hy' t ht]
    exact h.reverse.nonzero hx ht (h.original _ _ ht)
  refine ⟨h.original _, tendsto_norm_atTop_iff_cobounded.mpr ?_⟩
  exact ((tendsto_inversion_nhdsNE_center_cobounded one_ne_zero).comp hy0).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono hy')

end Plane.Evolution
