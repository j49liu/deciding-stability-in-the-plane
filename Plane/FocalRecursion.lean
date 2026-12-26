import Plane.FocalSolve

/-! # Formal Lyapunov function at a linear rotation -/
noncomputable section
namespace Plane.Focal
open Finset

variable {α : Type} {A : Subalgebra ℚ (α → ℝ)} {F : ℕ → Vector α}

/-- Terms of degrees 1,2,… in the vector field are indexed by 0,1,….
The degree of an integral term is two more than its index. -/
structure Recursion (A : Subalgebra ℚ (α → ℝ)) (F : ℕ → Vector α)
    (V : ℕ → Scalar α) (c : ℕ → α → ℝ) : Prop where
  base : V 0 = rad
  initial : c 0 = 0
  form : ∀ i, Form A (i+2) (V i)
  coeff : ∀ i, c i ∈ A
  odd : ∀ i, Odd i → c i = 0
  identity : ∀ i, ∑ k ∈ range (i+1), Lie (V k) (F (i-k)) = scale (c i) (radial (i+2))

private structure Stage (A : Subalgebra ℚ (α → ℝ)) (n : ℕ) where
  V : Scalar α
  c : α → ℝ
  form : Form A (n+2) V
  coeff : c ∈ A
  odd : Odd n → c = 0

private def remainder (F : ℕ → Vector α) (n : ℕ) (prev : ∀ i, i < n → Stage A i) :=
  ∑ i ∈ range n, if h : i < n then Lie (prev i h).V (F (n-i)) else 0

private theorem extend (hF : ∀ i, Field A (i+1) (F i))
    (n : ℕ) (prev : ∀ i, i < n → Stage A i) :
    ∃ s : Stage A n, remainder F n prev + Lie s.V J = scale s.c (radial (n+2)) := by
  have hr : Form A (n+2) (remainder F n prev) := by
    apply Form.sum
    intro i hi
    have ht := mem_range.mp hi
    rw [dite_eq_left ht]
    have hk := (prev i ht).form.lie (hF (n-i))
    rwa [show (i+2)-1+(n-i+1) = n+2 by omega] at hk
  obtain ⟨Q,c,hQ,hc,ho,hr⟩ := hr.solve
  refine ⟨⟨-Q,c,hQ.neg,hc,fun hi => ho (by obtain ⟨k,hk⟩ := hi; exact ⟨k+1,by omega⟩)⟩,?_⟩
  change remainder F n prev + Lie (-Q) J = scale c (radial (n+2))
  rw [hQ.lie_neg]
  funext a z
  simp [hr,scale]

private def step (hF : ∀ i, Field A (i+1) (F i))
    (n : ℕ) (prev : ∀ i, i < n → Stage A i) : Stage A n :=
  if h : n = 0 then h.symm ▸ (⟨rad,0,Form.radius A,A.zero_mem,fun _ => rfl⟩ : Stage A 0)
  else (extend hF n prev).choose

theorem all_orders (hJ : F 0 = J) (hF : ∀ i, Field A (i+1) (F i)) :
    ∃ (V : ℕ → Scalar α) (c : ℕ → α → ℝ), Recursion A F V c := by
  let seq : ∀ n, Stage A n := Nat.strongRec (step hF)
  have he (n : ℕ) : seq n = step hF n (fun i _ => seq i) := Nat.strongRec_eq _ _
  have h0 : seq 0 = ⟨rad,0,Form.radius A,A.zero_mem,fun _ => rfl⟩ := by
    rw [he 0]
    simp [step]
  refine ⟨fun n => (seq n).V,fun n => (seq n).c,
    ⟨by rw [h0],by rw [h0],fun i => (seq i).form,fun i => (seq i).coeff,
      fun i => (seq i).odd,?_⟩⟩
  intro n
  by_cases h : n = 0
  · subst n
    simp only [sum_range_succ,sum_range_zero,zero_add,tsub_zero,h0,hJ,rad_lie]
    funext a z
    simp [scale]
  rw [sum_range_succ,tsub_self,hJ]
  have hprev : (∑ k ∈ range n, Lie (seq k).V (F (n-k))) =
      remainder F n (fun i _ => seq i) := by
    apply sum_congr rfl
    intro i hi
    rw [dite_eq_left (mem_range.mp hi)]
  rw [hprev,he n]
  simp only [step,dite_eq_right h]
  exact (extend hF n (fun i _ => seq i)).choose_spec


/-- Any finite verified prefix can be continued by the homological solver.
This lets a search choose arbitrary homogeneous candidates at earlier orders. -/
theorem complete_prefix (hJ : F 0 = J) (hF : ∀ i, Field A (i+1) (F i))
    {V : ℕ → Scalar α} {c : ℕ → α → ℝ} {N : ℕ}
    (hV : ∀ i, Form A (i+2) (V i)) (hc : ∀ i, c i ∈ A)
    (ho : ∀ i, Odd i → c i = 0) (hv : V 0 = rad) (hz : c 0 = 0)
    (hh : ∀ i ≤ N, ∑ k ∈ range (i+1), Lie (V k) (F (i-k)) = scale (c i) (radial (i+2))) :
    ∃ W d, Recursion A F W d ∧ ∀ i ≤ N, d i = c i := by
  let init (n : ℕ) : Stage A n := ⟨V n,c n,hV n,hc n,ho n⟩
  let next (n : ℕ) (p : ∀ i, i < n → Stage A i) :=
    if n ≤ N then init n else (extend hF n p).choose
  let seq : ∀ n, Stage A n := Nat.strongRec next
  have he (i : ℕ) : seq i = next i (fun j _ => seq j) := Nat.strongRec_eq _ _
  have hi (i : ℕ) (h : i ≤ N) : seq i = init i := by rw [he]; simp [next,h]
  refine ⟨fun n => (seq n).V,fun n => (seq n).c,
    ⟨by rw [hi 0 (Nat.zero_le _)];exact hv,by rw [hi 0 (Nat.zero_le _)];exact hz,
      fun i => (seq i).form,fun i => (seq i).coeff,fun i => (seq i).odd,?_⟩,
    fun i h => congrArg Stage.c (hi i h)⟩
  intro n
  by_cases hn : n ≤ N
  · rw [hi n hn]
    refine Eq.trans ?_ (hh n hn)
    apply sum_congr rfl
    intro i h
    have := mem_range.mp h
    rw [hi i (by omega)]
  rw [sum_range_succ,tsub_self,hJ]
  have hprev : (∑ k ∈ range n, Lie (seq k).V (F (n-k))) =
      remainder F n (fun i _ => seq i) := by
    apply sum_congr rfl
    intro i h
    rw [dite_eq_left (mem_range.mp h)]
  rw [hprev,he n]
  simp only [next,ite_eq_right hn]
  exact (extend hF n (fun i _ => seq i)).choose_spec

end Plane.Focal
