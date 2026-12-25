import Plane.Jet

/-! # Jets of products and of an exponential with zero constant term -/
noncomputable section
namespace Plane.Jet.Known
open Scalar.Numeric
variable {α : Type} [Primcodable α]

theorem product {F : α × ℕ → Fn} (h : Known F) :
    Known (fun (p : α × ℕ) z => ∏ i ∈ Finset.range p.2, F (p.1,i) z) := by
  let P (a : α) (m : ℕ) (z : ℂ) := ∏ i ∈ Finset.range m, F (a,i) z
  have hp (a : α) (m : ℕ) : Differentiable ℂ (P a m) := by
    unfold P
    exact Differentiable.fun_finsetProd (fun i _ => h.entire _)
  let step (p : (α × ℕ × List QCode) × ℕ) :=
    ∑ j ∈ Finset.range (p.2+1), (p.2.choose j:ℂ) * table p.1.2.2 j *
      jet (F (p.1.1,p.1.2.1)) (p.2-j)
  refine ⟨fun p => hp _ _, tabulate (fun a m i => jet (P a m) i) ?_ step ?_ ?_⟩
  · simpa [P] using (one (α := α)).data
  · unfold step
    refine Exact.sum (Primrec.succ.comp .snd) ?_
    let X := ((α × ℕ × List QCode) × ℕ) × ℕ
    have hp : Primrec (fun p : X => p.1.1) := Primrec.fst.comp .fst
    have hn : Primrec (fun p : X => p.1.2) := Primrec.snd.comp .fst
    exact ((Exact.nat (choose.comp hn .snd)).mul
      (Exact.get (Primrec.snd.comp (Primrec.snd.comp hp)) .snd)).mul
      (h.data.comp (((Primrec.fst.comp hp).pair (Primrec.fst.comp
        (Primrec.snd.comp hp))).pair (Primrec.nat_sub.comp hn .snd)))
  · intro a m l i hi
    have he : P a (m+1) = P a m * F (a,m) := by
      funext z; simp [P,Finset.prod_range_succ]
    rw [he,jet,iteratedDeriv_mul (smooth (hp _ _)).contDiffAt
      (smooth (h.entire _)).contDiffAt]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp
    rw [hi j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

theorem sum {F : α × ℕ → Fn} (h : Known F) :
    Known (fun (p : α × ℕ) z => ∑ i ∈ Finset.range p.2, F (p.1,i) z) := by
  refine ⟨fun _ => Differentiable.fun_sum (fun i _ => h.entire _),?_⟩
  simp only [jet,iteratedDeriv_fun_sum (fun i _ => (smooth (h.entire _)).contDiffAt)]
  exact Exact.sum (Primrec.snd.comp .fst)
    (h.data.comp ((((Primrec.fst.comp .fst).comp .fst).pair .snd).pair (Primrec.snd.comp .fst)))

theorem exp {F : α → Fn} (h : Known F) (hz : ∀ a, F a 0 = 0) :
    Known fun a z => Complex.exp (F a z) := by
  let G (a : α) (z : ℂ) := Complex.exp (F a z)
  have hg (a : α) : Differentiable ℂ (G a) := (h.entire a).cexp
  have hr (a : α) (n : ℕ) : jet (G a) (n+1) = ∑ j ∈ Finset.range (n+1),
      (n.choose j:ℂ) * jet (G a) j * jet (F a) (n-j+1) := by
    have h' : deriv (G a) = G a * deriv (F a) := funext fun z =>
      ((h.entire a z).hasDerivAt.cexp).deriv
    rw [jet,iteratedDeriv_succ',h', iteratedDeriv_mul (smooth (hg _)).contDiffAt
      (smooth (h.entire a).deriv).contDiffAt]
    simp only [jet,iteratedDeriv_succ']
  let V (a : α) (m i : ℕ) := if i ≤ m then jet (G a) i else 0
  let S (p : (α × ℕ × List QCode) × ℕ) :=
    if p.2 = 0 then (1:ℂ) else if p.2 ≤ p.1.2.1 + 1 then
      ∑ j ∈ Finset.range p.2, ((p.2-1).choose j:ℂ) * table p.1.2.2 j *
        jet (F p.1.1) (p.2-1-j+1)
    else 0
  have hv : Exact (fun p : (α × ℕ) × ℕ => V p.1.1 p.1.2 p.2) := by
    refine tabulate V ?_ S ?_ ?_
    · simp only [V,Nat.le_zero]
      have he (a : α) (i : ℕ) : (if i = 0 then jet (G a) i else 0) =
          if i = 0 then (1:ℂ) else 0 := by by_cases hi : i = 0 <;> simp [hi,G,hz,jet]
      simp only [he]
      exact Exact.branch (Primrec.eq.comp .snd (.const 0)) Exact.one Exact.zero
    · unfold S
      refine Exact.branch (Primrec.eq.comp .snd (.const 0)) Exact.one
        (Exact.branch (Primrec.nat_le.comp .snd (Primrec.succ.comp
        (Primrec.fst.comp (Primrec.snd.comp .fst)))) (Exact.sum .snd ?_) Exact.zero)
      let X := ((α × ℕ × List QCode) × ℕ) × ℕ
      have hp : Primrec (fun p : X => p.1.1) := Primrec.fst.comp .fst
      have hn : Primrec (fun p : X => p.1.2 - 1) :=
        Primrec.nat_sub.comp (Primrec.snd.comp .fst) (.const _)
      exact ((Exact.nat (choose.comp hn .snd)).mul
        (Exact.get (Primrec.snd.comp (Primrec.snd.comp hp)) .snd)).mul
        (h.data.comp ((Primrec.fst.comp hp).pair (Primrec.succ.comp
          (Primrec.nat_sub.comp hn .snd))))
    · intro a m l i hi
      cases i with
      | zero => simp [S,V,jet,G,hz]
      | succ n =>
        by_cases hn : n ≤ m
        · simp only [S,V,Nat.succ_ne_zero,ite_false,Nat.succ_le_succ_iff,hn,ite_true,
            Nat.add_sub_cancel,hr]
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          rw [hi j (by omega)]
          simp only [V,hj'.trans hn,ite_true]
        · simp [S,V,hn]
  refine ⟨hg,?_⟩
  simpa [V] using hv.comp (show Primrec (fun p : α × ℕ => (p,p.2)) from Primrec.id.pair .snd)

end Plane.Jet.Known
