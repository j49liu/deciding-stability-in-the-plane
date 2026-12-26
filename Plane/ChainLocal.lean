import Plane.ChainIdeal

/-! # Evaluation at a chain and derivatives in a fixed direction -/
noncomputable section
namespace Plane.Chain
open Euler.Net Filter Topology Metric

def atPoint (v : ℕ → Pt → ℝ) (z : Pt) (i : ℕ) := v i z
def eval (v : ℕ → Pt → ℝ) (p : Poly) (z : Pt) := value (atPoint v z) p
def Vanishes (v : ℕ → Pt → ℝ) (p : Poly) := ∀ᶠ z in 𝓝 (0:Pt), eval v p z = 0

variable {e : ℕ} {v : ℕ → Pt → ℝ} {p q : Poly}

theorem System.env_letter (h : System e v) (i : ℕ) :
    ∀ᶠ z in 𝓝 (0:Pt), env e (atPoint v z) i = v i z := by
  by_cases hi : i < (get e).1.length
  · exact Eventually.of_forall fun z => by simp [env,hi,atPoint]
  have hr : row e i = (i-(get e).1.length,[],[]) := by
    rw [row,List.getD_eq_getElem?_getD,List.getElem?_eq_none (le_of_not_gt hi)]
    rfl
  obtain ⟨r,hpos,hh⟩ := Metric.eventually_nhds_iff.mp ((h.analytic i).eventually_analyticAt.and (h.equation i))
  have hd : DifferentiableOn ℝ (v i) (ball (0:Pt) r) :=
    fun _ hz => (hh hz).1.differentiableAt.differentiableWithinAt
  have hz : Set.EqOn (fderiv ℝ (v i)) 0 (ball (0:Pt) r) := by
    intro z ht
    ext w
    rw [(hh ht).2]
    simp [hr,value]
  filter_upwards [ball_mem_nhds (0:Pt) hpos] with z ht
  rw [env,ite_eq_right hi,← h.init]
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected hd hz
    (mem_ball_self hpos) ht

theorem System.env_value (h : System e v) (p : Poly) :
    ∀ᶠ z in 𝓝 (0:Pt), value (env e (atPoint v z)) p = eval v p z := by
  have hw (w : Word) : ∀ᶠ z in 𝓝 (0:Pt),
      Chain.word (env e (atPoint v z)) w = Chain.word (atPoint v z) w := by
    induction w with
    | nil => exact Eventually.of_forall fun _ => rfl
    | cons i w ih =>
      filter_upwards [h.env_letter i,ih] with z hi hh
      rw [word_cons,word_cons,hh,hi]; rfl
  induction p with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons w p ih =>
    filter_upwards [hw w,ih] with z h₁ h₂
    rw [eval,value_cons,value_cons,h₁,h₂]; rfl

theorem System.equal (h : System e v) (he : Equal e p q) : eval v p =ᶠ[𝓝 0] eval v q := by
  filter_upwards [h.env_value p,h.env_value q] with z hp hq
  exact hp.symm.trans ((he _).trans hq)

theorem shifted (z : Pt) (s : ℕ) :
    HasDerivAt (fun t => z + ray s t) (ray s 1) 0 :=
  (ray_diff s 0).const_add z


theorem System.direction (h : System e v) (p : Poly) (s : ℕ) :
    ∀ᶠ z in 𝓝 (0:Pt), HasDerivAt (fun t => eval v p (z + ray s t))
      (eval v (diff (along e s) p) z) 0 := by
  have hi (i : ℕ) : ∀ᶠ z in 𝓝 (0:Pt), HasDerivAt (fun t => v i (z + ray s t))
      (value (atPoint v z) (along e s i)) 0 := by
    filter_upwards [h.equation i,(h.analytic i).eventually_analyticAt] with z hz ha
    have hh : HasFDerivAt (v i) (fderiv ℝ (v i) z) (z + ray s 0) := by
      rw [ray_zero,add_zero]; exact ha.differentiableAt.hasFDerivAt
    have hd := hh.comp_hasDerivAt 0 (shifted z s)
    rw [hz] at hd
    rw [along_eq]
    simp only [Function.comp_def,ray,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul] at hd
    exact hd
  have hw (w : Word) : ∀ᶠ z in 𝓝 (0:Pt),
      HasDerivAt (fun t => Chain.word (atPoint v (z + ray s t)) w)
        (value (atPoint v z) (termDiff (along e s) w)) 0 := by
    induction w with
    | nil => exact Eventually.of_forall fun _ => hasDerivAt_const 0 (1:ℝ)
    | cons i w ih =>
      filter_upwards [hi i,ih] with z hh ht
      have hd := hh.mul ht
      simp only [ray_zero,add_zero] at hd
      simp only [word_cons,termDiff_cons]
      exact hd
  induction p with
  | nil => exact Eventually.of_forall fun _ => hasDerivAt_const 0 (0:ℝ)
  | cons w p ih =>
    filter_upwards [hw w,ih] with z hh ht
    simp only [eval,value_cons,diff,List.flatMap_cons,value_append]
    exact hh.add ht

theorem Vanishes.diff (hp : Vanishes v p) (h : System e v) (s : ℕ) :
    Vanishes v (Chain.diff (along e s) p) := by
  unfold Vanishes at *
  filter_upwards [eventually_eventually_nhds.mpr hp,h.direction p s] with z hz hd
  have ht : Tendsto (fun t => z + ray s t) (𝓝 0) (𝓝 z) := by
    simpa using (shifted z s).continuousAt.tendsto
  have he : (fun t => eval v p (z + ray s t)) =ᶠ[𝓝 0] fun _ => 0 := ht.eventually hz
  exact hd.unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq he)


theorem Vanishes.init (hp : Vanishes v p) (h : System e v) : value (initial e) p = 0 := by
  have he : atPoint v 0 = initial e := funext h.init
  rw [← he]
  exact (show ∀ᶠ z in 𝓝 (0:Pt), eval v p z = 0 from hp).self_of_nhds

end Plane.Chain
