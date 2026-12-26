import Plane.RadiusFormula
import Plane.RadiusBall

/-! # A common explicit radius for every subexpression in a formula -/
noncomputable section
namespace Plane.RadiusRule

variable {x : Z} {u B : ℝ} {d n : ℕ}

theorem Expr.control (p : Expr) (hx : ∀ i, (x i).im = 0) (hu : 2 ≤ u)
    (hb : B ≤ u^(d+1)) (hv : p.Valid x B) (hn : p.height ≤ n) :
    p.Every (fun q => Control x u (exponent d n) q.eval) := by
  have h1 : 1 ≤ u := by linarith
  have base (m : ℕ) : B ≤ u^(exponent d m) := by
    apply hb.trans
    exact pow_le_pow_right₀ h1 (by simpa [exponent] using
      (exponent_le (d := d) (Nat.zero_le m)))
  have grow {m : ℕ} {r : Expr}
      (h : r.Every (fun q => Control x u (exponent d m) q.eval)) :
      r.Every (fun q => Control x u (exponent d (m+1)) q.eval) :=
    h.imp fun _ hq => hq.mono hu (exponent_le (Nat.le_succ m))
  induction p generalizing n with
  | const a => exact Control.const hu ((show ‖(a:ℂ)‖ ≤ B from hv).trans (base n))
  | coord i => exact Control.coord hu i ((show ‖x i‖ ≤ B from hv).trans (base n))
  | add p q ih ik =>
    cases n with
    | zero => simp [height] at hn
    | succ n =>
      simp only [height,Nat.succ_le_succ_iff,max_le_iff] at hn
      have hp := ih hv.1 hn.1
      have hq := ik hv.2 hn.2
      exact ⟨(hp.root.add hu hq.root).mono hu (by rw [exponent_succ]; have := exponent_pos d n; omega),
        grow hp,grow hq⟩
  | mul p q ih ik =>
    cases n with
    | zero => simp [height] at hn
    | succ n =>
      simp only [height,Nat.succ_le_succ_iff,max_le_iff] at hn
      have hp := ih hv.1 hn.1
      have hq := ik hv.2 hn.2
      exact ⟨(hp.root.mul hu hq.root).mono hu (by rw [exponent_succ]; have := exponent_pos d n; omega),
        grow hp,grow hq⟩
  | sin p ih =>
    cases n with
    | zero => simp [height] at hn
    | succ n =>
      have hp := ih hv (n := n) (Nat.succ_le_succ_iff.mp hn)
      exact ⟨(hp.root.sin hu (p.real hx)).mono hu
        (by rw [exponent_succ]; have := exponent_pos d n; omega),grow hp⟩
  | inv p ih =>
    cases n with
    | zero => simp [height] at hn
    | succ n =>
      have hp := ih hv.1 (n := n) (Nat.succ_le_succ_iff.mp hn)
      have hh : ‖(p.eval x)⁻¹‖ ≤ u^(exponent d n) := hv.2.2.trans (base n)
      rw [norm_inv] at hh
      have hl : (u^(exponent d n))⁻¹ ≤ ‖p.eval x‖ := by
        simpa using inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr hv.2.1)) hh
      exact ⟨(hp.root.inv hu hl).mono hu
        (by rw [exponent_succ]; have := exponent_pos d n; omega),grow hp⟩

end Plane.RadiusRule
