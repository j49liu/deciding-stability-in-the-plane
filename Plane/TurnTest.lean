import Plane.MeshRE
import Plane.MeshTrial
import Plane.NetRoutines
import Plane.ScorePi

/-!
# Strict comparisons at one turn

For mesh size 1/(2n), round the lower approximation to 2π down to a
mesh time. The remaining arc lasts at most 1/n. The step estimate
certifies continued existence along this arc even for partial flows.
-/

noncomputable section
namespace Plane.Euler.Net
open Scalar Numeric Real Set

namespace Turn
open Escape.Heights
attribute [local irreducible] approx

def start (j : ℕ) := Encodable.encode (rat 1 (j+1), natQ 0)

theorem start_pr : Primrec start :=
  Primrec.encode.comp ((rat_pr.comp (.const 1) Primrec.succ).pair (.const _))

theorem start_pt (j : ℕ) : pt (start j) = ![1/((j:ℝ)+1),0] := by
  unfold pt start
  rw [unpack_encode]
  simp

def rounded (k : ℕ) := k * (approx k).1 / (approx k).2

theorem rounded_pr : Primrec rounded :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp .id (Primrec.fst.comp approx_primrec))
    (Primrec.snd.comp approx_primrec)

theorem rounded_gap (k : ℕ) :
    (rounded k:ℝ) ≤ k*π ∧ k*π ≤ (rounded k:ℝ)+2 := by
  have hd : (0:ℝ) < (approx k).2 := by exact_mod_cast denominator_pos k
  have h₁ : (rounded k:ℝ) ≤ k*lower k := by
    rw [lower,← mul_div_assoc,le_div_iff₀ hd]
    exact_mod_cast (Nat.div_mul_le_self (k*(approx k).1) (approx k).2)
  have h₂ : k*lower k < (rounded k:ℝ)+1 := by
    rw [lower,← mul_div_assoc,div_lt_iff₀ hd]
    exact_mod_cast (Nat.div_lt_iff_lt_mul (denominator_pos k)).mp
      (Nat.lt_succ_self (rounded k))
  have h₃ : k*((4:ℝ)/(4*k+1)) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_left (enclosure k).1 (by positivity)),?_⟩
  have h₄ := mul_le_mul_of_nonneg_left (enclosure k).2 (Nat.cast_nonneg (α := ℝ) k)
  rw [mul_add] at h₄
  linarith

def time (n : ℕ) : ℝ := (rounded (4*n):ℝ)*(1/((2*n:ℕ):ℝ))

theorem gap {n : ℕ} (hn : 0 < n) :
    time n ≤ 2*π ∧ 2*π ≤ time n + 1/(n:ℝ) := by
  have hh := rounded_gap (4*n)
  unfold time
  push_cast at hh ⊢
  constructor
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith
  · rw [← mul_div_assoc,mul_one,show 1/(n:ℝ) = 2/(2*(n:ℝ)) by field_simp,
      ← add_div,le_div_iff₀ (by positivity)]
    linarith

theorem horizon {n : ℕ} (hn : 0 < n) : rounded (4*n) ≤ 8*(2*n) := by
  have h := (gap hn).1.trans (by linarith [Real.pi_lt_four] : 2*π ≤ 8)
  rw [time,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h
  exact_mod_cast h

def error (M n : ℕ) := ((B M 8 + M : ℕ) : ℝ)/n

def Cert (p : Routines) (e j R M n k : ℕ) :=
  p.bound e R M ∧ 0 < n ∧ 4*M ≤ n ∧ 4*B M 8 ≤ n ∧
    Trial grid p e R (2*n) (rounded (4*n)) (start j) k

variable {p : Routines} {e j R M n k : ℕ} {f : Evolution Pt} {F : Pt → Pt}
    (hf : Traces f F) (hv : Valid grid p e F)

private theorem last_node {L i : ℕ} (h : Trial grid p e R n L i k) : ‖pt k‖ ≤ R := by
  obtain ⟨xs,_,hk,_,hm⟩ := h
  have h' := hm L (Nat.lt_succ_self _)
  rw [hk] at h'
  exact h'.le

include hf hv

theorem sound (h : Cert p e j R M n k) :
    f.live (pt (start j)) (2*π) ∧
    ‖f.run (pt (start j)) (2*π) - pt k‖ ≤ error M n := by
  obtain ⟨hb,hn,hm,he,hs⟩ := h
  let x := pt (start j)
  obtain ⟨hl,hk⟩ := check_trial hf hv hb (by omega : 0 < 2*n) (by omega)
    (by omega : 4*B M 8 ≤ 2*n) (horizon hn) (x := grid.pt (start j))
    (by rw [sub_self,norm_zero]; positivity) hs
  change f.live x (time n) at hl
  change ‖f.run x (time n) - pt k‖ ≤ _ at hk
  have hk' : ‖f.run x (time n) - pt k‖ ≤ (B M 8:ℝ)/n :=
    hk.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast
      (show n ≤ 2*n by omega)))
  have small := small_mesh hn hm he
  have hq : ‖f.run x (time n)‖ ≤ (R:ℝ)+1/4 := by
    have ha := small.error
    rw [div_mul_eq_mul_div,one_mul] at ha
    linarith [last_node hs,norm_le_norm_sub_add (f.run x (time n)) (pt k)]
  obtain ⟨hl',hm'⟩ := segment hf (hv.bounds _ _ hb) small hq
  have ht : 0 ≤ time n := by unfold time; positivity
  let δ := 2*π - time n
  have hmδ : δ ∈ Icc (0:ℝ) (1/n) := ⟨sub_nonneg.mpr (gap hn).1,
    sub_le_iff_le_add'.mpr (gap hn).2⟩
  have halt := (f.existence x _ _ ht hmδ.1).mpr ⟨hl,Evolution.live_mono hl' hmδ⟩
  rw [show 2*π = time n + δ by unfold δ; ring]
  refine ⟨halt,?_⟩
  rw [f.evolve _ _ _ ht hmδ.1 halt]
  have hδ := (hm' δ hmδ).trans (mul_le_mul_of_nonneg_left hmδ.2 (Nat.cast_nonneg _))
  rw [← mul_div_assoc,mul_one] at hδ
  rw [← sub_add_sub_cancel _ (f.run x (time n)) _,error,Nat.cast_add,add_div,add_comm ((B M 8:ℝ)/n)]
  exact (norm_add_le _ _).trans (add_le_add hδ hk')

theorem complete (hl : f.live (pt (start j)) (2*π)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R M n k, Cert p e j R M n k ∧ error M n < ε := by
  obtain ⟨R,hR⟩ := cylinder (isCompact_singleton (x := pt (start j)))
    (f := f) (T := 2*π) (fun _ h => by rwa [mem_singleton_iff.mp h])
  obtain ⟨M,hM⟩ := hv.get (R+1)
  obtain ⟨m,hm⟩ := exists_nat_gt (((B M 8 + M : ℕ) : ℝ)/ε)
  let n := m + 4*M + 4*B M 8 + 1
  have hn : 0 < n := by omega
  have hl' : ∀ t ∈ Icc 0 (time n), f.live (grid.pt (start j)) t ∧
      ‖f.run (grid.pt (start j)) t‖ + 1 ≤ R :=
    fun t ht => hR _ (mem_singleton _) _ ⟨ht.1,ht.2.trans (gap hn).1⟩
  obtain ⟨k,hk,_⟩ := make_trial hf hv hM (by omega : 0 < 2*n) (by omega)
    (by omega : 4*B M 8 ≤ 2*n) (horizon hn) hl'
  refine ⟨R+1,M,n,k,⟨hM,hn,by omega,by omega,hk⟩,?_⟩
  rw [error,div_lt_iff₀ (by positivity),mul_comm,← div_lt_iff₀ hε]
  exact hm.trans_le (Nat.cast_le.mpr (show m ≤ n by omega))

omit hf hv

def passes (side : Bool) (j M n k : ℕ) :=
  if side then (1:ℝ)/(j+1) + error M n < ‖pt k‖
  else ‖pt k‖ + error M n < (1:ℝ)/(j+1)

def test (p : Routines) (side : Bool) (e j : ℕ) :=
  ∃ R M n k, Cert p e j R M n k ∧ passes side j M n k

theorem enumerable (p : Routines) (side : Bool) : Enumerable (test p side) := by
  let P (z : ℕ × ℕ) (w : ℕ × ℕ × ℕ × ℕ) :=
    Cert p z.1 z.2 w.1 w.2.1 w.2.2.1 w.2.2.2 ∧ passes side z.2 w.2.1 w.2.2.1 w.2.2.2
  unfold Enumerable
  apply (enum_exists (P := P) ?_).of_eq
  · intro z; simp only [P,test,Prod.exists]
  have hx := Primrec.fst (α := ℕ × ℕ) (β := ℕ × ℕ × ℕ × ℕ)
  have hy := Primrec.snd (α := ℕ × ℕ) (β := ℕ × ℕ × ℕ × ℕ)
  have he := Primrec.fst.comp hx
  have hj := Primrec.snd.comp hx
  have hR := Primrec.fst.comp hy
  have hM := Primrec.fst.comp (Primrec.snd.comp hy)
  have hn := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hy))
  have hk := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hy))
  refine both (conditions p he hR hM hn (.const 8) (trial_re grid p he hR
    (Primrec.nat_mul.comp (.const 2) hn) (rounded_pr.comp (Primrec.nat_mul.comp (.const 4) hn))
    (start_pr.comp hj) hk)) ?_
  have hB := Primrec.nat_add.comp (B_primrec.comp hM (.const 8)) hM
  have hq := hk.pair ((Primrec.const 1).pair ((Primrec.succ.comp hj).pair (hB.pair hn)))
  cases side
  · apply (Euler.pre grid.near hq).of_eq
    intro y
    simp [passes,error,grid]
  · apply (Euler.pre grid.far hq).of_eq
    intro y
    simp [passes,error,grid]

include hf hv in
theorem spec (j : ℕ) :
    (test p false e j ↔ f.live (pt (start j)) (2*π) ∧
      ‖f.run (pt (start j)) (2*π)‖ < 1/((j:ℝ)+1)) ∧
    (test p true e j ↔ f.live (pt (start j)) (2*π) ∧
      1/((j:ℝ)+1) < ‖f.run (pt (start j)) (2*π)‖) := by
  let x := f.run (pt (start j)) (2*π)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨R,M,n,k,h,hk⟩
    obtain ⟨hl,he⟩ := sound hf hv h
    refine ⟨hl,?_⟩
    simp only [passes,Bool.false_eq_true,ite_false] at hk
    linarith [norm_le_norm_sub_add x (pt k)]
  · rintro ⟨hl,hs⟩
    obtain ⟨R,M,n,k,h,hk⟩ := complete hf hv hl (half_pos (sub_pos.mpr hs))
    refine ⟨R,M,n,k,h,?_⟩
    simp only [passes,Bool.false_eq_true,ite_false]
    linarith [(sound hf hv h).2,norm_le_norm_add_norm_sub x (pt k)]
  · rintro ⟨R,M,n,k,h,hk⟩
    obtain ⟨hl,he⟩ := sound hf hv h
    refine ⟨hl,?_⟩
    simp only [passes,ite_true] at hk
    linarith [norm_le_norm_add_norm_sub x (pt k)]
  · rintro ⟨hl,hs⟩
    obtain ⟨R,M,n,k,h,hk⟩ := complete hf hv hl (half_pos (sub_pos.mpr hs))
    refine ⟨R,M,n,k,h,?_⟩
    simp only [passes,ite_true]
    linarith [(sound hf hv h).2,norm_le_norm_sub_add x (pt k)]

end Turn

theorem turn_tests {f : ℕ → Evolution Pt} {F : ℕ → Pt → Pt} {D : ℕ → Prop} {o : Oracle}
    (hv : ∀ e, D e → Accurate o e (F e)) (hf : ∀ e, D e → Traces (f e) (F e)) :
    ∃ L R : ℕ → ℕ → Prop, Scalar.Enumerable L ∧ Scalar.Enumerable R ∧ ∀ e, D e → ∀ j : ℕ,
      let x : Pt := ![1/((j:ℝ)+1),0]
      (L e j ↔ (f e).live x (2*π) ∧ ‖(f e).run x (2*π)‖ < 1/((j:ℝ)+1)) ∧
      (R e j ↔ (f e).live x (2*π) ∧ 1/((j:ℝ)+1) < ‖(f e).run x (2*π)‖) := by
  refine ⟨Turn.test (routines o) false,Turn.test (routines o) true,
    Turn.enumerable _ _,Turn.enumerable _ _,fun e he j => ?_⟩
  simpa only [Turn.start_pt] using Turn.spec (hf e he) (valid (hv e he)) j

end Plane.Euler.Net
