import Plane.CubeTaylorBounds
import Plane.CubeTaylorFold

/-! # Enumerating finite coefficient certificates -/
noncomputable section
namespace Plane.Pad.Power
open Euler Scalar.Numeric
variable {n : ℕ} {α : Type} [Primcodable α]

def Cert (p : Program n) (e R d N : ℕ) (l : List ℕ) :=
  p.cutoff e R d N ∧ ∀ k < cut n N, p.coeff e (enumerate n k) (use n l k)

theorem cert_re (p : Program n) {e R d N : α → ℕ} {l : α → List ℕ}
    (he : Primrec e) (hr : Primrec R) (hd : Primrec d) (hn : Primrec N) (hl : Primrec l) :
    REPred (fun z => Cert p (e z) (R z) (d z) (N z) (l z)) := by
  have ht := pre p.cutoff_re (he.pair (hr.pair (hd.pair hn)))
  apply both ht
  apply enum_all ((cut_pr n).comp hn)
  have hk := (enumerate_pr n).comp (Primrec.snd (α := α))
  have hv := use_pr n (hl.comp .fst) .snd
  have hh := pre p.coeff_re ((he.comp .fst).pair (hk.pair hv))
  exact hh

def small (n R m k : ℕ) (l : List ℕ) :=
  ‖read (use n l k)‖ < (m:ℝ) / (R:ℝ)^degree (enumerate n k)

theorem small_pr (n : ℕ) {R m k : α → ℕ} {l : α → List ℕ} (hr : Primrec R)
    (hm : Primrec m) (hk : Primrec k) (hl : Primrec l) :
    PrimrecPred (fun a => small n (R a) (m a) (k a) (l a)) := by
  have hd := (degree_pr n).comp ((enumerate_pr n).comp hk)
  have hv := (column_pr n).comp (use_pr n hl hk)
  apply (Cube.norm_lt_pr hv (Net.rat_pr.comp hm (Net.Series.pow_pr.comp hr hd))).of_eq
  intro a
  have hh (v : VectorCode n) : (fun i => val (column v i)) = (sep n).symm (read v) :=
    funext fun i => (column_eq v i).symm
  simp only [small,hh,LinearIsometryEquiv.norm_map,Net.rat_val,Nat.cast_pow]

def cap (p : Program n) (e R M : ℕ) := ∃ w : ℕ × ℕ × List ℕ,
    Cert p e (2*(R+1)) 1 w.2.1 w.2.2 ∧
      (∀ k < cut n w.2.1, small n (2*(R+1)) w.1 k w.2.2) ∧
      cut n w.2.1 * w.1 + 1 = M

theorem cap_re (p : Program n) :
    REPred (fun z : ℕ × ℕ × ℕ => cap p z.1 z.2.1 z.2.2) := by
  unfold cap
  apply enum_exists
  have ho := Primrec.fst (α := ℕ × ℕ × ℕ) (β := ℕ × ℕ × List ℕ)
  have hr := Primrec.nat_mul.comp (.const 2)
    (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp ho)))
  have hw := Primrec.snd (α := ℕ × ℕ × ℕ) (β := ℕ × ℕ × List ℕ)
  have hm := Primrec.fst.comp hw
  have hn := Primrec.fst.comp (Primrec.snd.comp hw)
  have hl := Primrec.snd.comp (Primrec.snd.comp hw)
  have hc := (cut_pr n).comp hn
  apply both (cert_re p (Primrec.fst.comp ho) hr (.const 1) hn hl)
  refine both ?_ (Primrec.eq.comp (Primrec.succ.comp (Primrec.nat_mul.comp hc hm))
    (Primrec.snd.comp (Primrec.snd.comp ho))).computablePred.to_re
  apply enum_all hc
  exact (small_pr n (hr.comp .fst) (hm.comp .fst) .snd (hl.comp .fst)).computablePred.to_re

def sample (p : Program n) (V : Args → ℕ) (e d i j : ℕ) := ∃ w : ℕ × ℕ × List ℕ,
    ‖point n i‖ < (w.1:ℝ) ∧ Cert p e w.1 d w.2.1 w.2.2 ∧
      V (i,cut n w.2.1,w.2.2) = j

theorem sample_re (p : Program n) {V : Args → ℕ} (hv : Primrec V) :
    REPred (fun z : ℕ × ℕ × ℕ × ℕ => sample p V z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold sample
  apply enum_exists
  have ho := Primrec.fst (α := ℕ × ℕ × ℕ × ℕ) (β := ℕ × ℕ × List ℕ)
  have hi := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ho))
  have hw := Primrec.snd (α := ℕ × ℕ × ℕ × ℕ) (β := ℕ × ℕ × List ℕ)
  have hr := Primrec.fst.comp hw
  have hn := Primrec.fst.comp (Primrec.snd.comp hw)
  have hl := Primrec.snd.comp (Primrec.snd.comp hw)
  refine both ?_ (both (cert_re p (Primrec.fst.comp ho) hr
    (Primrec.fst.comp (Primrec.snd.comp ho)) hn hl)
    (Primrec.eq.comp (hv.comp (hi.pair (((cut_pr n).comp hn).pair hl)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ho)))).computablePred.to_re)
  simp only [point_norm]
  exact ((Cube.norm_lt_pr ((Cube.unpack_pr (n+2)).comp hi)
    (natQ_pr.comp hr)).of_eq (fun _ => by simp only [nat_val]; rfl)).computablePred.to_re

end Plane.Pad.Power
