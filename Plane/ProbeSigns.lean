import Plane.ProbeOps
import Plane.ProbeCoords

namespace Plane.Probe
open Euler Euler.Net Scalar Numeric

variable {α β : Type} [Primcodable α] [Primcodable β] {D : Region α} {f g : α → Pt → ℝ}

theorem Known.num (q : QCode) : Known D (fun _ _ => val q) := Known.const (.const _)
theorem Known.one : Known D (fun _ _ => 1) := by simpa using Known.num (D := D) (natQ 1)
theorem Known.zero : Known D (fun _ _ => 0) := by simpa using Known.num (D := D) (natQ 0)

theorem Known.neg (h : Known D f) : Known D (fun a x => -f a x) := by
  simpa using (Known.num (D := D) (negQ (natQ 1))).mul h

theorem Known.sub (h : Known D f) (k : Known D g) :
    Known D (fun a x => f a x - g a x) := by simpa [sub_eq_add_neg] using h.add k.neg

theorem Known.pos (h : Known D f) : Tested D (fun a x => 0 < f a x) := by
  let R (a : α) (u : Ball) (x : Pt) := |f a x - val u.1| < val u.2 ∧ val u.2 < val u.1
  have ht := Tested.exists_ (D := D) (R := R)
    ((show Tested _ _ from h).and (test_lt (Primrec.snd.comp .snd) (Primrec.fst.comp .snd)))
  refine ht.iff fun a x _ => ⟨?_,?_⟩
  · rintro ⟨u,hv,hr⟩
    linarith [(abs_lt.mp hv).1]
  intro hv
  obtain ⟨u,hu,he⟩ := fine (f a x) (half_pos hv)
  exact ⟨u,hu,by linarith [(abs_lt.mp hu).2]⟩

theorem Known.lt (hf : Known D f) (hg : Known D g) : Tested D (fun a x => f a x < g a x) :=
  (hg.sub hf).pos.iff (fun _ _ _ => sub_pos)

theorem Known.ne (hf : Known D f) (hg : Known D g) : Tested D (fun a x => f a x ≠ g a x) :=
  ((hf.lt hg).or (hg.lt hf)).iff (fun _ _ _ => ne_iff_lt_or_gt.symm)

def code (k : Fin 2) (i : ℕ) : QCode := if k = 0 then (unpack i).1 else (unpack i).2

theorem code_pr (k : Fin 2) : Primrec (code k) := by
  unfold code
  by_cases h : k = 0
  · simpa [h] using Primrec.fst.comp unpack_pr
  simpa [h] using Primrec.snd.comp unpack_pr

@[simp] theorem code_val (k : Fin 2) (i : ℕ) : val (code k i) = pt i k := by
  fin_cases k <;> simp [code]

theorem Known.coord (k : Fin 2) : Known D (fun _ x => x k) := by
  let T (z : Input (α × Ball)) :=
    val (addQ (absQ (subQ (code k z.2.1) z.1.2.1)) (rat 1 z.2.2)) < val z.1.2.2
  have hT : REPred T := by
    refine ((ltQ_pr.comp (addQ_pr.comp (absQ_pr.comp (subQ_pr.comp
      ((code_pr k).comp (Primrec.fst.comp .snd)) (Primrec.fst.comp (Primrec.snd.comp .fst))))
      (rat_pr.comp (.const 1) (Primrec.snd.comp .snd))) (Primrec.snd.comp
        (Primrec.snd.comp .fst))).computablePred.to_re).of_eq (fun _ => ltQ_iff _ _)
  refine ⟨T,hT,?_,?_⟩
  · rintro ⟨a,q,r⟩ x hx i d hi hv
    simp only [T,add_val,abs_val,sub_val,code_val,rat_val,Nat.cast_one] at hv
    have h : |x k - pt i k| ≤ 1/(d:ℝ) := (norm_le_pi_norm (x - pt i) k).trans hi
    exact (abs_sub_le _ (pt i k) _).trans_lt (by linarith)
  rintro ⟨a,q,r⟩ x hx hv
  refine (Close.fine (x := x) (half_pos (sub_pos.mpr hv))).mono ?_
  rintro i d ⟨h,h'⟩
  rw [dist_eq_norm] at h
  have he : |pt i k - x k| ≤ ‖pt i - x‖ := norm_le_pi_norm (pt i - x) k
  simp only [T,add_val,abs_val,sub_val,code_val,rat_val,Nat.cast_one]
  linarith [abs_sub_le (pt i k) (x k) (val q)]

def K (D : Region α) (z : α → Pt → ℂ) :=
  Known D (fun a x => (z a x).re) ∧ Known D (fun a x => (z a x).im)

variable {z : α → Pt → ℂ}

theorem K.normSq (h : K D z) : Known D (fun a x => ‖z a x‖^2) :=
  ((h.1.mul h.1).add (h.2.mul h.2)).eq fun _ _ => by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]

theorem K.weaken {D' : Region α} (h : K D z) (hh : ∀ a x, D' a x → D a x) :
    K D' z := ⟨h.1.weaken hh,h.2.weaken hh⟩

theorem K.precomp (h : K D z) {u : β → α} (hu : Primrec u) :
    K (fun b => D (u b)) (fun b => z (u b)) := ⟨h.1.precomp hu,h.2.precomp hu⟩

end Plane.Probe
