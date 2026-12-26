import Plane.FlowDerivative

/-!
# Reversing compact trajectory segments inside a sector

The time change only uses the speed on the given compact arc. Clamping
the parameter at both ends extends the speed to a positive continuous
function and gives ordinary derivatives at the endpoints.
-/
noncomputable section
namespace Plane.Sector
open Evolution Set

variable {f b : Evolution ℂ} {F B : ℂ → ℂ} {S : Set ℂ} {c : ℂ → ℝ}

private theorem agree {X Y : ℝ → ℂ} {g : ℝ → ℝ} {T : ℝ}
    (hl : LocallyLipschitz B) (hg : Continuous g)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt X (g t • B (X t)) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt Y (g t • B (Y t)) t)
    (he : X 0 = Y 0) : EqOn X Y (Icc 0 T) := by
  have hxc : ContinuousOn X (Icc 0 T) :=
    fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have hyc : ContinuousOn Y (Icc 0 T) :=
    fun t ht => (hy t ht).continuousAt.continuousWithinAt
  let K := X '' Icc 0 T ∪ Y '' Icc 0 T
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hxc).union
    (isCompact_Icc.image_of_continuousOn hyc)
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hl.locallyLipschitzOn
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    hg.continuousOn
  have hLip (t : ℝ) (ht : t ∈ Ico 0 T) :
      LipschitzOnWith (M.toNNReal * L) (fun z => g t • B z) K := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx' y hy'
    rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul ((hM t (Ico_subset_Icc_self ht)).trans (Real.le_coe_toNNReal M))
      (hL.dist_le_mul x hx' y hy') dist_nonneg (by positivity)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t z => g t • B z)
    (s := fun _ => K) hLip hxc (fun t ht => (hx t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩) hyc
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) he

variable (hf : f.Solves F) (hb : b.Solves B) (hl : LocallyLipschitz B)
  (hc : ContinuousOn c S) (hp : ∀ x ∈ S, 0 < c x) (he : ∀ x ∈ S, F x = -(c x • B x))
  (hw : ∀ x t, 0 ≤ t → b.live x t)
include hf hb hl hc hp he hw

theorem reverse_clock {x : ℂ} {T : ℝ} (ht : 0 ≤ T) (hx : f.live x T)
    (hs : ∀ t ∈ Icc 0 T, f.run x t ∈ S) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ StrictMono τ ∧ τ 0 = 0 ∧
      ∀ t ∈ Icc 0 T, b.run (f.run x T) (τ t) = f.run x (T-t) := by
  let X (t : ℝ) := f.run x (T-t)
  have hr (t : ℝ) (h : t ∈ Icc 0 T) : T-t ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  have hd (t : ℝ) (h : t ∈ Icc 0 T) : HasDerivAt X (c (X t) • B (X t)) t := by
    have hd' := (hf x (T-t) (hr t h).1 (live_mono hx (hr t h))).scomp t
      ((hasDerivAt_id' t).const_sub T)
    rw [he _ (hs _ (hr t h)), neg_one_smul, neg_neg] at hd'
    exact hd'
  let r (t : ℝ) := max 0 (min T t)
  have hrc : Continuous r := continuous_const.max (continuous_const.min continuous_id)
  have hri (t : ℝ) : r t ∈ Icc 0 T := ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩
  have hX : ContinuousOn X (Icc 0 T) := fun t h => (hd t h).continuousAt.continuousWithinAt
  let g (t : ℝ) := c (X (r t))
  have hg : Continuous g :=
    hc.comp_continuous (hX.comp_continuous hrc hri) (fun t => hs _ (hr _ (hri t)))
  have hg' (t : ℝ) (h : t ∈ Icc 0 T) : g t = c (X t) := by
    simp [g, r, min_eq_right h.2, max_eq_right h.1]
  let τ (t : ℝ) := ∫ u in (0:ℝ)..t, g u
  have hτ (t : ℝ) : HasDerivAt τ (g t) t := (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hz : τ 0 = 0 := by simp [τ]
  have hm : StrictMono τ := strictMono_of_deriv_pos fun t => by
    rw [(hτ t).deriv]
    exact hp _ (hs _ (hr _ (hri t)))
  have hn (t : ℝ) (h : 0 ≤ t) : 0 ≤ τ t := hz ▸ hm.monotone h
  let Y := b.run (f.run x T) ∘ τ
  have hY (t : ℝ) (h : t ∈ Icc 0 T) : HasDerivAt Y (g t • B (Y t)) t :=
    (hb _ (τ t) (hn _ h.1) (hw _ _ (hn _ h.1))).scomp t (hτ t)
  have hxy : EqOn Y X (Icc 0 T) := agree hl hg hY
    (fun t h => by rw [hg' t h]; exact hd t h) (by simp [Y, X, hz, b.start])
  exact ⟨τ, continuous_iff_continuousAt.mpr (fun t => (hτ t).continuousAt), hm, hz,
    fun _ h => hxy h⟩

theorem reverse_segment {x : ℂ} {T : ℝ} (ht : 0 ≤ T) (hx : f.live x T)
    (hs : ∀ t ∈ Icc 0 T, f.run x t ∈ S) :
    ∃ U : ℝ, 0 ≤ U ∧ b.run (f.run x T) U = x ∧ ∀ u ∈ Icc 0 U, b.run (f.run x T) u ∈ S := by
  obtain ⟨τ, hτ, hm, hz, hv⟩ := reverse_clock hf hb hl hc hp he hw ht hx hs
  refine ⟨τ T, hz ▸ hm.monotone ht, ?_, ?_⟩
  · rw [hv _ (right_mem_Icc.mpr ht), sub_self, f.start]
  intro u hu
  have hu' : u ∈ Icc (τ 0) (τ T) := by rwa [hz]
  obtain ⟨t, h, rfl⟩ := intermediate_value_Icc ht hτ.continuousOn hu'
  rw [hv _ h]
  exact hs _ ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

theorem segment_iff (hl' : LocallyLipschitz F) (hw' : ∀ x t, 0 ≤ t → f.live x t)
    (x y : ℂ) :
    (∃ T : ℝ, 0 ≤ T ∧ f.run x T = y ∧ ∀ t ∈ Icc 0 T, f.run x t ∈ S) ↔
      (∃ U : ℝ, 0 ≤ U ∧ b.run y U = x ∧ ∀ u ∈ Icc 0 U, b.run y u ∈ S) := by
  constructor
  · rintro ⟨T, ht, rfl, hs⟩
    exact reverse_segment hf hb hl hc hp he hw ht (hw' _ _ ht) hs
  · rintro ⟨U, hu, rfl, hs⟩
    have hi : ∀ z ∈ S, B z = -((c z)⁻¹ • F z) := by
      intro z hz
      rw [he z hz, smul_neg, neg_neg, inv_smul_smul₀ (hp z hz).ne']
    exact reverse_segment hb hf hl' (hc.inv₀ (fun z hz => (hp z hz).ne'))
      (fun z hz => inv_pos.mpr (hp z hz)) hi hw' hu (hw _ _ hu) hs

end Plane.Sector
