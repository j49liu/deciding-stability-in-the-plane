import Plane.FoliateLiftGraph

/-! # Leading-coefficient tests on the two axes of a corner -/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries Resolve Filter Topology
open BlowupJet (sign sign_ne second)
open Escape (coords)

variable {A : Jet} {F : Pt → Pt} {r t : ℝ} {s i j : Bool} {n : ℕ}

def AxisSign (A : Jet) (s : Bool) (x t : ℝ) :=
  ∃ n, (∀ k < n, A (idx s k) (second s) = 0) ∧
    0 < t * x ^ n * A (idx s n) (second s)

def axis_point (s : Bool) (x : ℝ) : Pt := if s then ![x,0] else ![0,x]

private def B (s : Bool) (A : Jet) (p : Index) : Pt :=
  fun _ => if p.2 = 0 then A (idx s p.1) (second s) else 0

private def H (s : Bool) (F : Pt → Pt) (w : Pt) : Pt :=
  fun _ => F (axis_point s (w 0)) (second s)

private def perm (s : Bool) : Index ≃ Index := if s then Equiv.refl _ else Equiv.prodComm _ _

private theorem axis_tendsto (s : Bool) :
    Tendsto (fun w : Pt => axis_point s (w 0)) (𝓝 0) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro k
  cases s <;> fin_cases k <;>
    first | exact tendsto_const_nhds | exact (continuous_apply 0).continuousAt

private theorem axis_expansion (s : Bool) (hf : Expansion A F) :
    Expansion (B s A) (H s F) := by
  filter_upwards [(axis_tendsto s).eventually hf] with w hw
  have hv := (proj (second s)).hasSum ((perm s).hasSum_iff.mpr hw)
  apply tendsto_pi_nhds.mpr
  intro k
  have hs : HasSum (fun p => term (B s A) w p k) (H s F w k) := by
    apply hv.congr_fun
    rintro ⟨i,j⟩
    by_cases hj : j = 0
    · subst j
      cases s <;> simp [proj,B,perm,term,axis_point,idx]
    cases s <;> simp [proj,B,perm,term,axis_point,hj,zero_pow hj]
  simpa only [HasSum,Finset.sum_apply] using! hs

theorem axis_factor (hf : Expansion A F) (hl : ∀ k < n, A (idx s k) (second s) = 0) :
    ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧ g 0 = A (idx s n) (second s) ∧
      ∀ᶠ x in 𝓝 (0:ℝ), F (axis_point s x) (second s) = x ^ n * g x := by
  have hd : BlowupJet.Divisible n (B s A) := by
    intro k m hk
    funext l
    simp [B,hl k hk]
  obtain ⟨G,hg,he⟩ := BlowupJet.divide_near (axis_expansion s hf) hd
  have ht : Expansion (BlowupJet.divide n (B s A)) G := hg
  let v (x : ℝ) : Pt := fun _ => x
  have hv : ContinuousAt v 0 := (continuous_pi fun _ => continuous_id).continuousAt
  refine ⟨fun x => G (v x) 0,?_,?_,?_⟩
  · exact (continuous_apply 0).continuousAt.comp (f := G ∘ v)
      (ht.analytic.continuousAt.comp (f := v) hv)
  · change G 0 0 = _
    rw [ht.center]
    simp [BlowupJet.divide,B]
  filter_upwards [hv.tendsto.eventually he] with x hx
  exact congrFun hx 0

theorem axis_sign_iff {x : ℝ} (hf : Expansion A F) (hx : x ≠ 0) (ht : t ≠ 0) :
    AxisSign A s x t ↔
      ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < t * F (axis_point s (x*y)) (second s) := by
  have he (n : ℕ) (hl : ∀ k < n, A (idx s k) (second s) = 0)
      (hn : A (idx s n) (second s) ≠ 0) :
      (0 < t * x^n * A (idx s n) (second s)) ↔
        ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < t * F (axis_point s (x*y)) (second s) := by
    obtain ⟨g,hg,h0,hf'⟩ := axis_factor hf hl
    have hu : Tendsto (fun y : ℝ => x*y) (𝓝 0) (𝓝 0) := by
      simpa using! ((continuous_const (y := x)).mul continuous_id).tendsto (0:ℝ)
    have hv : Tendsto (fun y : ℝ => t*x^n*g (x*y)) (𝓝 0)
        (𝓝 (t*x^n*A (idx s n) (second s))) := by
      simpa [Function.comp_def,h0] using (hg.tendsto.comp hu).const_mul (t*x^n)
    have hh : (∀ᶠ y in 𝓝[>] (0:ℝ), 0 < t * F (axis_point s (x*y)) (second s)) ↔
        ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < t*x^n*g (x*y) := by
      apply eventually_congr
      filter_upwards [(hu.eventually hf').filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with y hy hp
      rw [hy,mul_pow,show t * (x^n*y^n*g (x*y)) = t*x^n*g (x*y)*y^n by ring,
        mul_pos_iff_of_pos_right (pow_pos (show 0 < y from hp) n)]
    rw [hh]
    rcases lt_or_gt_of_ne (mul_ne_zero (mul_ne_zero ht (pow_ne_zero n hx)) hn) with h|h
    · have hh := (hv.eventually (gt_mem_nhds h)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      exact ⟨fun hp => (h.not_gt hp).elim,fun hp => by
        obtain ⟨y,hy,hp⟩ := (hh.and hp).exists
        exact (hy.not_gt hp).elim⟩
    exact ⟨fun _ => (hv.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds,fun _ => h⟩
  constructor
  · rintro ⟨n,hl,hp⟩
    exact (he n hl (right_ne_zero_of_mul hp.ne')).mp hp
  intro hp
  classical
  have hn : ∃ n, A (idx s n) (second s) ≠ 0 := by
    by_contra! hz
    have hz' : B s A = 0 := by funext p k; simp [B,hz]
    have hv : ∀ᶠ w in 𝓝 (0:Pt), H s F w = 0 := by
      have hu := axis_expansion s hf
      rw [hz'] at hu
      filter_upwards [hu] with w hw
      exact hw.unique (hasSum_zero.congr_fun fun p => by simp [term])
    have hu : Tendsto (fun y : ℝ => fun _ : Fin 2 => x*y) (𝓝 0) (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro k
      simpa using! ((continuous_const (y := x)).mul continuous_id).tendsto (0:ℝ)
    obtain ⟨y,hy,hw⟩ := (hp.and ((hu.eventually hv).filter_mono nhdsWithin_le_nhds)).exists
    exact hy.ne' (mul_eq_zero_of_right t (congrFun hw 0))
  have hl : ∀ k < Nat.find hn, A (idx s k) (second s) = 0 := fun k hk => by_contra
    fun h => (Nat.not_le_of_gt hk) (Nat.find_min' hn h)
  exact ⟨_,hl,(he _ hl (Nat.find_spec hn)).mpr hp⟩

theorem corner_test_iff (hf : Expansion A F) (hr : r ≠ 0) :
    CornerTest F r i j ↔ AxisSign A true (sign i) (-sign i * r) ∧
      AxisSign A false (sign j) (-sign j * r) := by
  rw [CornerTest,axis_sign_iff hf (sign_ne _) (mul_ne_zero (neg_ne_zero.mpr (sign_ne _)) hr),
    axis_sign_iff hf (sign_ne _) (mul_ne_zero (neg_ne_zero.mpr (sign_ne _)) hr)]
  apply and_congr
  · apply eventually_congr
    filter_upwards with x
    have he : coords (mirror i j (x:ℂ)) = axis_point true (sign i*x) := by
      funext k
      fin_cases k <;> simp [axis_point,mirror]
    rw [backward_re_apply,he]
    simp [second,mul_assoc]
  apply eventually_congr
  filter_upwards with y
  have he : coords (mirror i j ⟨0,y⟩) = axis_point false (sign j*y) := by
    funext k
    fin_cases k <;> simp [axis_point,mirror]
  rw [backward_im_apply,he]
  simp [second,mul_assoc]

def SignTest (A : Jet) (F : Pt → Pt) (b : Bool) (r : ℝ) (i j : Bool) :=
  if A (0,0) = 0 then
    if b then AxisSign A true (sign i) (-sign i * r) ∧ AxisSign A false (sign j) (-sign j * r)
    else 0 < -r * A (1,0) 0 ∨ A (1,0) 0 = 0 ∧ GraphSign F (sign i) (-sign i * r)
  else b = false ∧ sign i * (r * A (0,0) 0) < 0

theorem test_iff {b : Bool} (hf : Expansion A F) (hr : r ≠ 0) :
    Test A F b r i j ↔ SignTest A F b r i j := by
  simp only [Test,SignTest,corner_test_iff hf hr,single_test_iff hr]

theorem incoming_sign {b : Bool} (hf : Expansion A F) (ha : Alone F) (hr : r ≠ 0)
    (ht : Terminal A b) : Incoming F r (region b i j) ↔ SignTest A F b r i j :=
  (incoming_terminal hf ha hr ht).trans (test_iff hf hr)

end Plane.Foliate
