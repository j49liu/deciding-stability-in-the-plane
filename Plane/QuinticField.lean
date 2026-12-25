import Plane.OscMaximal
import Plane.ScoreDecay

/-!
# The quintic example with a real parameter

The radial estimate supplies compact forward bounds, for arbitrary a,
and arbitrarily small invariant disks when a ≠ 0.
-/

noncomputable section
namespace Plane.Quintic
open Evolution Real Set Filter Topology

def gain (a : ℝ) (z : ℂ) := z.im^2 - z.re^2 - 2*(‖z‖^2)^2 - a^2
def shear (z : ℂ) := z.re^2 + z.im^4

def field (a : ℝ) (z : ℂ) : ℂ :=
  ⟨gain a z * z.re + z.im * shear z, gain a z * z.im⟩

theorem field_formula (a : ℝ) (z : ℂ) :
    field a z = (z.im^2-z.re^2-2*‖z‖^4-a^2:ℝ) • z + ((z.im*(z.re^2+z.im^4):ℝ):ℂ) := by
  apply Complex.ext <;> simp only [field,gain,shear,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring

@[simp] theorem field_zero (a : ℝ) : field a 0 = 0 := by
  apply Complex.ext <;> simp [field]

theorem smooth (a : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (field a) := by
  have hx : ContDiff ℝ n (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have hy : ContDiff ℝ n (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have hr : ContDiff ℝ n (fun z : ℂ => ‖z‖^2) := contDiff_norm_sq ℝ
  have hg : ContDiff ℝ n (gain a) :=
    (((hy.pow 2).sub (hx.pow 2)).sub (contDiff_const.mul (hr.pow 2))).sub contDiff_const
  have hs : ContDiff ℝ n shear := (hx.pow 2).add (hy.pow 4)
  have he : field a = fun z => ((field a z).re:ℂ) + ((field a z).im:ℂ)*Complex.I :=
    funext fun z => (Complex.re_add_im _).symm
  rw [he]
  exact (Complex.ofRealCLM.contDiff.comp ((hg.mul hx).add (hy.mul hs))).add
    ((Complex.ofRealCLM.contDiff.comp (hg.mul hy)).mul contDiff_const)

theorem norm_sq (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]

def rate (a : ℝ) (z : ℂ) := 2 * inner ℝ z (field a z)

theorem rate_bound (a : ℝ) (z : ℂ) :
    rate a z ≤ ‖z‖^2 * (2*z.im^2 - z.re^2 - 3*(‖z‖^2)^2 - 2*a^2) := by
  have he : rate a z = 2*gain a z*‖z‖^2 + 2*z.re*z.im*shear z := by
    rw [rate,Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im,norm_sq]
    simp only [field]
    ring
  have hp : 2*z.re*z.im ≤ ‖z‖^2 := by rw [norm_sq]; nlinarith [sq_nonneg (z.re-z.im)]
  have hs : shear z ≤ z.re^2 + (‖z‖^2)^2 := by
    unfold shear
    rw [norm_sq,show z.im^4 = (z.im^2)^2 by ring]
    gcongr
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [he]
  calc
    _ ≤ 2*gain a z*‖z‖^2 + ‖z‖^2 * (z.re^2 + (‖z‖^2)^2) :=
      add_le_add_right (mul_le_mul hp hs (by unfold shear; positivity) (sq_nonneg _)) _
    _ = _ := by unfold gain; ring

theorem rate_shear (a : ℝ) (z : ℂ) :
    rate a z ≤ 3*shear z := by
  refine (rate_bound a z).trans ?_
  have h := mul_nonneg (sq_nonneg ‖z‖) (show 0 ≤ 3*(‖z‖^2)^2 + 2*a^2 by positivity)
  unfold shear
  rw [norm_sq] at h ⊢
  linarith [sq_nonneg (z.re^2-z.im^2),sq_nonneg (z.re^2),sq_nonneg (z.im^2),
    sq_nonneg z.re,sq_nonneg (z.re*z.im)]

def flow (a : ℝ) := LocalFlow.evolution (smooth a) (field_zero a)

theorem solves (a : ℝ) : (flow a).Solves (field a) :=
  LocalFlow.evolution_solves (smooth a) (field_zero a)

theorem realizes (a : ℝ) : ODE.Realizes (flow a) (field a) :=
  LocalFlow.realizes (smooth a) (field_zero a)

variable {a t : ℝ} {z : ℂ}

theorem disk {R : ℝ} (h : ∀ w : ℂ, ‖w‖^2 = R → rate a w < 0)
    (hz : ‖z‖^2 ≤ R) (ht : 0 ≤ t) (hl : (flow a).live z t) :
    ‖(flow a).run z t‖^2 ≤ R := by
  have hd (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivAt (fun s => ‖(flow a).run z s‖^2) (rate a ((flow a).run z u)) u :=
    (solves a z u hu.1 (live_mono hl hu)).norm_sq
  exact image_le_of_deriv_right_lt_deriv_boundary
    (a := 0) (b := t) (f := fun s => ‖(flow a).run z s‖^2)
    (f' := fun u => rate a ((flow a).run z u)) (B := fun _ => R) (B' := fun _ => 0)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (by simpa [(flow a).start] using hz) (fun u => hasDerivAt_const u _) (fun _ _ => h _)
    (right_mem_Icc.mpr ht)

theorem complete (a : ℝ) : (flow a).ForwardComplete := by
  intro z
  let R := ‖z‖+1
  have hR : 1 ≤ R := by unfold R; linarith [norm_nonneg z]
  refine (flow a).continuation z R (fun t ht hl => ?_)
  have hb : ‖(flow a).run z t‖^2 ≤ R^2 := by
    refine disk (fun w hw => ?_) (by unfold R; nlinarith [norm_nonneg z]) ht hl
    refine (rate_bound a w).trans_lt (mul_neg_of_pos_of_neg (by nlinarith) ?_)
    have hy : w.im^2 ≤ ‖w‖^2 := by rw [norm_sq]; exact le_add_of_nonneg_left (sq_nonneg _)
    have hr : 1 ≤ ‖w‖^2 := by nlinarith
    nlinarith [sq_nonneg w.re,sq_nonneg a]
  nlinarith

theorem stable (ha : a ≠ 0) : (flow a).LS := by
  intro ε hε
  let δ := min (ε/2) |a|
  have hp : 0 < δ := lt_min (by positivity) (abs_pos.mpr ha)
  have hδ : δ^2 ≤ a^2 := by simpa using pow_le_pow_left₀ hp.le (min_le_right (ε/2) |a|) 2
  refine ⟨δ,hp,fun z hz t ht => ⟨complete a z t ht,?_⟩⟩
  have hb : ‖(flow a).run z t‖^2 ≤ δ^2 := by
    refine disk (fun w hw => ?_) (pow_le_pow_left₀ (norm_nonneg _) hz.le _) ht (complete a z t ht)
    refine (rate_bound a w).trans_lt (mul_neg_of_pos_of_neg (by nlinarith) ?_)
    have hy : w.im^2 ≤ ‖w‖^2 := by rw [norm_sq]; exact le_add_of_nonneg_left (sq_nonneg _)
    have hr : 0 < (‖w‖^2)^2 := by rw [hw]; positivity
    linarith [sq_nonneg w.re]
  have hl : δ ≤ ε/2 := min_le_left _ _
  nlinarith

theorem derivative (a : ℝ) (z : ℂ) (ht : 0 ≤ t) :
    HasDerivAt ((flow a).run z) (field a ((flow a).run z t)) t :=
  solves a z t ht (complete a z t ht)

end Plane.Quintic
