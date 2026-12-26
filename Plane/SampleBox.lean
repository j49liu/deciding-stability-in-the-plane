import Plane.NetSineValues

/-! # Certified scalar arithmetic on the rational grid -/
noncomputable section
namespace Plane.Return.Focus
open Euler.Net Scalar.Numeric Filter

def Evaluable (f : ℕ → Pt → ℝ) := ∃ A, Evaluates A f

namespace Evaluable

variable {f g : ℕ → Pt → ℝ}

theorem rational {u : Pt → ℝ} {q : ℕ → QCode}
    (hq : Primrec q) (hu : ∀ i, val (q i) = u (pt i)) : Evaluable (fun _ => u) := by
  refine ⟨_, Box.pt_pr.comp (hq.comp (Primrec.fst.comp .snd)), ?_, ?_⟩
  · intro e i n _
    rw [← hu i]
    exact Box.pt_contains _
  · intro e i
    rw [← hu i]
    exact Box.const_converges (l := atTop (α := ℕ)) (q i)

theorem nat (n : ℕ) : Evaluable (fun _ _ => (n : ℝ)) :=
  rational (.const (natQ n)) (fun _ => nat_val _)

theorem coord (j : Fin 2) : Evaluable (fun _ z => z j) := by
  fin_cases j
  · exact rational (Primrec.fst.comp unpack_pr) (fun _ => rfl)
  · exact rational (Primrec.snd.comp unpack_pr) (fun _ => rfl)

theorem add (hf : Evaluable f) (hg : Evaluable g) :
    Evaluable (fun e z => f e z + g e z) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨_, Box.add_pr.comp hA.prim hB.prim, ?_, fun e i => (hA.conv e i).add (hB.conv e i)⟩
  intro e i n hv
  simp only [Box.Valid,Box.add,Bool.and_eq_true] at hv
  exact (hA.sound _ _ _ hv.1).add (hB.sound _ _ _ hv.2)

theorem neg (hf : Evaluable f) : Evaluable (fun e z => -f e z) := by
  obtain ⟨A,hA⟩ := hf
  exact ⟨_, Box.neg_pr.comp hA.prim, fun e i n hv => (hA.sound e i n hv).neg,
    fun e i => (hA.conv e i).neg⟩

theorem sub (hf : Evaluable f) (hg : Evaluable g) :
    Evaluable (fun e z => f e z - g e z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Evaluable f) (hg : Evaluable g) :
    Evaluable (fun e z => f e z * g e z) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨_, Box.mul_pr.comp hA.prim hB.prim, ?_, fun e i => (hA.conv e i).mul (hB.conv e i)⟩
  intro e i n hv
  simp only [Box.Valid,Box.mul,Bool.and_eq_true] at hv
  exact (hA.sound _ _ _ hv.1).mul (hB.sound _ _ _ hv.2)

theorem inv (hf : Evaluable f) (hne : ∀ e z, f e z ≠ 0) :
    Evaluable (fun e z => (f e z)⁻¹) := by
  obtain ⟨A,hA⟩ := hf
  refine ⟨_, Box.inv_pr.comp hA.prim, ?_, fun e i => (hA.conv e i).inv (hne e _)⟩
  intro e i n hv
  have ha : Box.Valid (A (e,i,n)) := by
    simp only [Box.Valid,Box.inv,Bool.and_eq_true] at hv
    exact hv.1
  exact ((hA.sound e i n ha).inv hv).2

theorem exp (hf : Evaluable f) : Evaluable (fun e z => Real.exp (f e z)) := by
  obtain ⟨A,hA⟩ := hf
  refine ⟨_, Box.exp_pr.comp hA.prim (Primrec.snd.comp .snd), ?_,
    fun e i => (hA.conv e i).exp tendsto_id⟩
  intro e i n hv
  apply Box.Contains.exp _ hv
  apply hA.sound
  simp only [Box.Valid,Box.exp,Bool.and_eq_true] at hv
  exact hv.1

/-- An exact rational substitution into a one-variable sine expression. -/
theorem sine_at {u : Pt → ℝ} {q : ℕ → QCode} {s : ℕ → ℝ → ℝ}
    (hs : Sine (fun e (z : Pt) => s e (z 0)))
    (hq : Primrec q) (hu : ∀ i, val (q i) = u (pt i)) :
    Evaluable (fun e z => s e (u z)) := by
  obtain ⟨A,hA⟩ := sine_values hs
  let j (i : ℕ) := Encodable.encode ((q i,natQ 0) : Code)
  have hj : Primrec j := Primrec.encode.comp (hq.pair (.const _))
  have he (i : ℕ) : pt (j i) 0 = u (pt i) := by simp only [pt_zero,j,unpack_encode,hu]
  refine ⟨fun p => A (p.1,j p.2.1,p.2.2), hA.prim.comp
      (Primrec.fst.pair ((hj.comp (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd))),
    ?_, ?_⟩
  · intro e i n hv
    rw [← he i]
    exact hA.sound _ _ _ hv
  · intro e i
    rw [← he i]
    exact hA.conv e (j i)

theorem zero_at_origin (hf : Evaluable f) :
    Evaluable (fun e z => if z = 0 then 0 else f e z) := by
  obtain ⟨A,hA⟩ := hf
  let pos (i : ℕ) := ltQ (natQ 0) (normQ (unpack i))
  have hp : PrimrecPred pos := ltQ_pr.comp (.const _) (normQ_pr.comp unpack_pr)
  have he (i : ℕ) : pos i ↔ pt i ≠ 0 := by simp [pos,ltQ_iff]
  let B : Evaluation := fun p => if pos p.2.1 then A p else Box.pt (natQ 0)
  have hb : Primrec B := Primrec.ite (hp.comp (Primrec.fst.comp .snd)) hA.prim (.const _)
  refine ⟨B,hb,?_,?_⟩
  · intro e i n hv
    by_cases hi : pt i = 0
    · simpa [B,he,hi] using Box.pt_contains (natQ 0)
    · simp only [B,he,hi,ne_eq,not_false_eq_true,ite_true,ite_false] at hv ⊢
      exact hA.sound _ _ _ hv
  · intro e i
    by_cases hi : pt i = 0
    · simpa [B,he,hi] using Box.const_converges (l := atTop (α := ℕ)) (natQ 0)
    · simpa [B,he,hi] using hA.conv e i

end Evaluable
end Plane.Return.Focus
