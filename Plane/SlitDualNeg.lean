import Plane.SlitProgram
import Plane.ProbeExitNeg

/-! # Negating the input data

The reverse program pairs each coefficient with an exact name for its
negative. It keeps the original domain of analyticity and remainder bounds.
-/

noncomputable section
namespace Plane.ChooseRay
open Isolates Euler Euler.Net Focal
open Focal.Exact (algebraicNames)

def negGraph (v : Read) (g : Graph) : Graph :=
  fun e i j y => ∃ x, g e i j x ∧ v y.1 = -v x.1 ∧ v y.2 = -v x.2

variable {g : Graph} {e : ℕ} {X : Pt → Pt} {p : Isolates.Series} {q : Tails}

theorem negGraph_re (v : Exact) (hg : Isolates.Enumerable g) :
    Isolates.Enumerable (negGraph v.val g) := by
  unfold Isolates.Enumerable negGraph at *
  apply enum_exists
  have hz := Primrec.fst (α := ℕ × ℕ × ℕ × Coeff) (β := Coeff)
  have he := Primrec.fst.comp hz
  have hi := Primrec.fst.comp (Primrec.snd.comp hz)
  have hj := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hz))
  have hy := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hz))
  have hu := Euler.pre hg (he.pair (hi.pair (hj.pair .snd)))
  refine both hu ?_
  exact both ((Exact.Known.code v (Primrec.fst.comp hy)).eq_re
      (Exact.Known.code v (Primrec.fst.comp .snd)).neg)
    ((Exact.Known.code v (Primrec.snd.comp hy)).eq_re
      (Exact.Known.code v (Primrec.snd.comp .snd)).neg)

theorem neg_program (v : Exact) (h : Program v.val g e X p) :
    Program v.val (negGraph v.val g) e (-X) (-p) := by
  refine ⟨by simp [h.zero],h.expansion.neg,?_,?_⟩
  · intro i j
    obtain ⟨x,hx⟩ := h.total i j
    obtain ⟨n,hn⟩ := v.rat (-1)
    exact ⟨(v.mul n x.1,v.mul n x.2),x,hx,by simp [v.mul_spec,hn],by simp [v.mul_spec,hn]⟩
  intro k y hy z
  unfold negGraph at hy
  choose! x hx using hy
  rw [FormalMultilinearSeries.neg_apply,neg_apply,
    h.exact k x (fun i hi => (hx i hi).1)]
  unfold homogeneous
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨_,h₁,h₂⟩ := hx i (Finset.mem_range.mp hi)
  funext t
  fin_cases t <;> simp [h₁,h₂]

theorem Tails.Bounds.neg (h : Tails.Bounds q e X p) : Tails.Bounds q e (-X) (-p) := by
  refine ⟨h.total,fun k d C hq z hz => ?_⟩
  have eq : (-p).partialSum (k+1) z = -p.partialSum (k+1) z := by
    simp only [FormalMultilinearSeries.partialSum,FormalMultilinearSeries.neg_apply,
      neg_apply,Finset.sum_neg_distrib]
  rw [Pi.neg_apply,eq,neg_sub_neg,norm_sub_rev]
  exact h.bound k d C hq z hz

variable {D : ℕ → Prop} {f b : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}

def Names.neg (h : Names D f b F) : Names D b f (fun i => -F i) where
  g := negGraph algebraicNames.val h.g
  q := h.q
  k := h.k
  coeff := negGraph_re algebraicNames h.coeff
  tails := h.tails
  radius := h.radius
  oracle := h.oracle.reverse (fun i _ hi => h.backward i hi)
  expansion i hi := by
    obtain ⟨p,hp,ht⟩ := h.expansion i hi
    simp only [pointField_neg]
    exact ⟨-p,neg_program _ hp,ht.neg⟩
  analytic i hi z hz := (h.analytic i hi z hz).neg
  lip i hi := (h.lip i hi).neg
  reverse i hi := (h.reverse i hi).symm
  backward i hi := by simpa using h.oracle.solves i hi
  isolated i hi := by
    obtain ⟨R,hR,h₁⟩ := h.isolated i hi
    exact ⟨R,hR,fun z hz hu => neg_ne_zero.mpr (h₁ z hz hu)⟩
  absent i hi := (h.absent i hi).symm

end Plane.ChooseRay
