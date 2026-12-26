import Plane.FoliateLiftFactor

/-! # The analytic sign tests at a terminal point -/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries Resolve Filter Topology BlowupLift Departure
open BlowupJet (sign sign_ne)

variable {A : Jet} {F : Pt → Pt} {r : ℝ} {i j b : Bool}

/-- The sole implicit graph is used when the normal eigenvalue vanishes. -/
def SingleTest (A : Jet) (F : Pt → Pt) (r : ℝ) (i j : Bool) :=
  0 < -r * A (1,0) 0 ∨ (A (1,0) 0 = 0 ∧
    ∃ ψ, Nullcline (fun w => (backward F r i j w).im) ψ ∧
      ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < (backward F r i j (graph ψ x)).re)

def CornerTest (F : Pt → Pt) (r : ℝ) (i j : Bool) :=
  (∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < (backward F r i j (x:ℂ)).re) ∧
    ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < (backward F r i j ⟨0,y⟩).im

def Test (A : Jet) (F : Pt → Pt) (b : Bool) (r : ℝ) (i j : Bool) :=
  if A (0,0) = 0 then
    if b then CornerTest F r i j else SingleTest A F r i j
  else b = false ∧ sign i * (r * A (0,0) 0) < 0

private theorem sign_along {p g d : ℂ → ℝ} {u : ℝ → ℂ}
    (he : ∀ᶠ w in 𝓝 0, g w = d w * p w)
    (hu : Tendsto u (𝓝 0) (𝓝 0)) (hx : ∀ x, d (u x) = x) :
    (∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < p (u x)) ↔ ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < g (u x) := by
  apply eventually_congr
  filter_upwards [(hu.eventually he).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with x hh hp
  rw [hh,hx,mul_pos_iff_of_pos_left (show 0 < x from hp)]

theorem incoming_single (hf : Expansion A F) (ha : Alone F) (hr : r ≠ 0)
    (hz : F 0 = 0) (hi : Inv A false) (hd : Diagonal A) :
    Incoming F r (region false i j) ↔ SingleTest A F r i j := by
  obtain ⟨p,hp,h0,he⟩ := backward_re hf hi r i j
  have hb : backward F r i j 0 = 0 := by simp [backward_zero hr,hz]
  have hn : p 0 ≠ 0 ∨ fderiv ℝ (fun w => (backward F r i j w).im) 0 Complex.I ≠ 0 := by
    rw [h0,backward_vertical hf]
    exact hd.imp (mul_ne_zero (neg_ne_zero.mpr hr)) (mul_ne_zero (neg_ne_zero.mpr hr))
  rw [incoming_singular hf hr hz,ite_eq_right (by decide : false ≠ true),
    single_iff (backward_analytic hf r i j) hp hb he (backward_alone ha hr i j) hn,
    SingleTest,h0]
  simp only [neg_mul,mul_eq_zero,neg_eq_zero,hr,false_or]
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  apply exists_congr
  intro ψ
  apply and_congr_right
  intro hψ
  have ht : Tendsto (graph ψ) (𝓝 0) (𝓝 0) := by
    have he : graph ψ 0 = 0 := Complex.ext rfl hψ.2.1
    simpa only [he] using (graph_analytic hψ.1).continuousAt.tendsto
  exact sign_along (d := Complex.re) (g := fun w => (backward F r i j w).re) he ht fun _ => rfl

theorem incoming_corner (hf : Expansion A F) (ha : Alone F) (hr : r ≠ 0)
    (hz : F 0 = 0) (hi : Inv A false) (hj : Inv A true) (hd : Diagonal A) :
    Incoming F r (region true i j) ↔ CornerTest F r i j := by
  obtain ⟨p,hp,h0,he⟩ := backward_re hf hi r i j
  obtain ⟨q,hq,h1,hf'⟩ := backward_im hf hj r i j
  have hb : backward F r i j 0 = 0 := by simp [backward_zero hr,hz]
  have hn : p 0 ≠ 0 ∨ q 0 ≠ 0 := by
    rw [h0,h1]
    exact hd.imp (mul_ne_zero (neg_ne_zero.mpr hr)) (mul_ne_zero (neg_ne_zero.mpr hr))
  rw [incoming_singular hf hr hz,ite_eq_left (rfl : true = true),
    Corner.corner_iff (backward_analytic hf r i j) hb hp hq he hf' (backward_alone ha hr i j) hn,
    CornerTest]
  apply and_congr
  · exact sign_along (d := Complex.re) (g := fun w => (backward F r i j w).re)
      (u := Complex.ofReal) he (by simpa using Complex.continuous_ofReal.tendsto 0)
      (fun _ => rfl)
  have ht : Tendsto (fun y : ℝ => Complex.mk 0 y) (𝓝 0) (𝓝 0) :=
    (analytic_pair (x := fun _ : ℝ => 0) analyticAt_const analyticAt_id).continuousAt.tendsto
  exact sign_along (d := Complex.im) (g := fun w => (backward F r i j w).im)
    hf' ht (fun _ => rfl)

theorem incoming_free (hf : Expansion A F) (hr : r ≠ 0) :
    Incoming F r (region false i j) ↔ Arrives (r • complexify F) (sign i) := by
  constructor
  · rintro ⟨z,a,h,_,ha⟩
    refine ⟨_,_,h.scaled hr,?_⟩
    filter_upwards [ha] with t ht
    refine ⟨?_,ht.2.1⟩
    rcases mul_pos_iff.mp ht.1 with hh|hh
    · exact div_pos hh.2 hh.1
    exact div_pos_of_neg_of_neg hh.2 hh.1
  rintro ⟨z,a,h,ha⟩
  have hg := h.unscaled hr (named hf).analytic
  refine ⟨_,_,hg,hg.direction (ha.mono fun _ ht => right_ne_zero_of_mul ht.2.ne'),?_⟩
  filter_upwards [ha] with t ht
  refine ⟨?_,ht.2,by simp⟩
  rw [mul_left_comm,← sq]
  exact mul_pos ht.1 (sq_pos_of_ne_zero hr)

private theorem obstructed (hf : Expansion A F) (hr : r ≠ 0) (hz : F 0 ≠ 0)
    (hc : Inv A false ∨ (b = true ∧ Inv A true)) :
    ¬ Incoming F r (region b i j) := by
  rw [incoming_sector hf hr]
  let X := -backward F r i j
  have ha : AnalyticAt ℝ X 0 := (backward_analytic hf r i j).neg
  have hu : X 0 ≠ 0 := by simp [X,backward_zero hr,hz]
  intro h
  obtain ⟨z,a,h,hp⟩ := h
  rcases hc with hi|⟨hb,hj⟩
  · obtain ⟨p,_,_,he⟩ := backward_re hf hi r i j
    have ht : Tendsto (fun y : ℝ => Complex.mk 0 y) (𝓝 0) (𝓝 0) :=
      (analytic_pair (x := fun _ : ℝ => 0) analyticAt_const analyticAt_id).continuousAt.tendsto
    have hv : ∀ᶠ y : ℝ in 𝓝 0, (X ⟨0,y⟩).re = 0 := by
      filter_upwards [ht.eventually he] with y hy
      simp [X,hy]
    have hn : (X 0).im ≠ 0 := fun he => hu (Complex.ext hv.self_of_nhds he)
    apply invariant (d := 1) ha hn hv
    exact ⟨_,_,h,hp.mono fun t ht => ⟨ht.1,by simpa using ht.2.1⟩⟩
  obtain ⟨q,_,_,he⟩ := backward_im hf hj r i j
  have ht : Tendsto (fun x : ℝ => Complex.mk x 0) (𝓝 0) (𝓝 0) :=
    (analytic_pair (y := fun _ : ℝ => 0) analyticAt_id analyticAt_const).continuousAt.tendsto
  have hv : ∀ᶠ x : ℝ in 𝓝 0, (field true X ⟨0,x⟩).re = 0 := by
    filter_upwards [ht.eventually he] with x hx
    change (X ⟨x,0⟩).im = 0
    simp [X,hx]
  have hn : (field true X 0).im ≠ 0 := fun hu' => hu (Complex.ext hu' hv.self_of_nhds)
  apply invariant (d := 1) (h.oriented true).analytic hn hv
  exact ⟨_,_,h.oriented true,hp.mono fun t ht =>
    ⟨ht.1,by rw [one_mul];exact ht.2.2 hb⟩⟩

theorem incoming_terminal (hf : Expansion A F) (ha : Alone F) (hr : r ≠ 0)
    (ht : Terminal A b) : Incoming F r (region b i j) ↔ Test A F b r i j := by
  rw [Test]
  by_cases hz : A (0,0) = 0
  · rw [ite_eq_left hz]
    have h0 := hf.center.trans hz
    cases b
    · have hu : Inv A false ∧ Diagonal A := by simpa [Terminal,hz] using ht
      exact incoming_single hf ha hr h0 hu.1 hu.2
    have hu : Inv A false ∧ Inv A true ∧ Diagonal A :=
      (ht.2.resolve_left (not_ne_iff.mpr hz))
    exact incoming_corner hf ha hr h0 hu.1 hu.2.1 hu.2.2
  rw [ite_eq_right hz]
  have h0 := hf.center.trans_ne hz
  cases b
  · by_cases hx : A (0,0) 0 = 0
    · have hi := (ht.resolve_left (not_ne_iff.mpr hx)).1
      simp [obstructed (b := false) (i := i) (j := j) hf hr h0 (.inl hi),hx]
    have hh : ((r • complexify F) 0).re = r * A (0,0) 0 := by
      simp [complexify,hf.center]
    rw [incoming_free hf hr,transverse_iff (F := r • complexify F) (analyticAt_const.smul (named hf).analytic)
      (hh.trans_ne (mul_ne_zero hr hx)) (sign_ne i),hh]
    simp
  have hu : Inv A false ∨ (true = true ∧ Inv A true) := ht.1.imp_right (fun h => ⟨rfl,h⟩)
  simp [obstructed (i := i) (j := j) hf hr h0 hu]

end Plane.Foliate
