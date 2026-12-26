import Plane.WeakSlope
import Plane.CircuitHyperClock

/-! # The decreasing additive traversal in normalized time -/
noncomputable section
namespace Plane.Weak
open Filter Topology Real Set
open Foliate.Circuit.Hyper (profile profile_deriv profile_bounds)

def root (k : ℕ) (v : ℝ) := v ^ (-(k:ℝ)⁻¹)

def path (k : ℕ) (q L t : ℝ) := root k (q * exp (L * (1-t)))

def actionVelocity (M : P → ℝ) (k : ℕ) (q γ L t y : ℝ) :=
  let v := q * exp (L*(1-t))
  let X := root k v
  (-L) * (v + γ) * y - L * X * M (X,y) * y

def length (k : ℕ) (q x : ℝ) := log (pole k x / q)

variable {k : ℕ} {x q L t : ℝ}

theorem root_pos (k : ℕ) (hx : 0 < x) : 0 < root k x := rpow_pos_of_pos hx _

theorem root_pole (hk : 0 < k) (hx : 0 < x) : root k (pole k x) = x := by
  rw [root,pole,rpow_def_of_pos (inv_pos.mpr (pow_pos hx _)),log_inv,log_pow]
  rw [show -((k:ℝ)*log x) * -(k:ℝ)⁻¹ = log x by field_simp,exp_log hx]

theorem pole_root (hk : 0 < k) (hx : 0 < x) : pole k (root k x) = x := by
  rw [root,pole,rpow_def_of_pos hx,← exp_nat_mul]
  rw [show (k:ℝ) * (log x * -(k:ℝ)⁻¹) = -log x by field_simp,exp_neg,exp_log hx,inv_inv]

theorem root_tends (hk : 0 < k) : Tendsto (root k) atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop (inv_pos.mpr (by exact_mod_cast hk))

theorem path_eq (hq : 0 < q) (k : ℕ) (L : ℝ) :
    path k q L = profile (root k q) (L / (k:ℝ)) := by
  funext t
  simp only [path,profile,root,rpow_def_of_pos (mul_pos hq (exp_pos _)),
    rpow_def_of_pos hq,log_mul hq.ne' (exp_pos _).ne',log_exp,← exp_add]
  congr 1
  ring

theorem path_deriv (hq : 0 < q) (k : ℕ) (L t : ℝ) :
    HasDerivAt (path k q L) (L * (path k q L t / (k:ℝ))) t := by
  rw [path_eq hq]
  convert! profile_deriv (root k q) (L / (k:ℝ)) t using 1
  ring

theorem path_bounds (hk : 0 < k) (hq : 0 < q) (hL : 0 < L) (ht : t ∈ Icc (0:ℝ) 1) :
    path k q L t ∈ Ioc 0 (root k q) := by
  rw [path_eq hq]
  exact profile_bounds (root_pos k hq) (div_pos hL (by positivity)) ht

theorem path_pole (hk : 0 < k) (hq : 0 < q) (L t : ℝ) :
    pole k (path k q L t) = q * exp (L * (1-t)) := pole_root hk (mul_pos hq (exp_pos _))

theorem velocity_eq (hk : 0 < k) (hq : 0 < q) (M : P → ℝ) (γ L t y : ℝ) :
    actionVelocity M k q γ L t y = -(slope k γ M (path k q L t,y) * L) * y := by
  simp only [slope,actionVelocity,path]
  rw [pole_root hk (mul_pos hq (exp_pos _))]
  ring

theorem pole_anti (hk : 0 < k) : StrictAntiOn (pole k) (Ioi 0) := by
  intro x hx y _ hxy
  exact inv_strictAnti₀ (pow_pos hx k) (pow_lt_pow_left₀ hxy (le_of_lt hx) hk.ne')

theorem length_anti (hk : 0 < k) (hq : 0 < q) : StrictAntiOn (length k q) (Ioi 0) := by
  intro x hx y hy hxy
  exact log_lt_log (div_pos (inv_pos.mpr (pow_pos hy k)) hq)
    (div_lt_div_of_pos_right (pole_anti hk hx hy hxy) hq)

theorem ends (hk : 0 < k) (hq : 0 < q) (hx : x ∈ Ioo 0 (root k q)) :
    0 < length k q x ∧ path k q (length k q x) 0 = x ∧
      path k q (length k q x) 1 = root k q := by
  have hu : q < pole k x :=
    (pole_root hk hq).symm.trans_lt (pole_anti hk hx.1 (root_pos k hq) hx.2)
  refine ⟨log_pos ((one_lt_div hq).mpr hu),?_,by simp [path]⟩
  simp only [path,length,sub_zero,mul_one,exp_log (div_pos (hq.trans hu) hq),
    mul_div_cancel₀ _ hq.ne',root_pole hk hx.1]

theorem length_tends (hk : 0 < k) (hq : 0 < q) :
    Tendsto (length k q) (𝓝[>] 0) atTop := by
  have hp : Tendsto (fun x : ℝ => x^k) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.mono self_mem_nhdsWithin fun x hx => pow_pos hx k⟩
    simpa [zero_pow hk.ne'] using!
      (continuousAt_id (x := (0:ℝ))).pow k |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have ht := (tendsto_inv_nhdsGT_zero.comp hp).atTop_mul_const (inv_pos.mpr hq)
  unfold length pole
  simpa only [div_eq_mul_inv,Function.comp_def] using tendsto_log_atTop.comp ht

end Plane.Weak
