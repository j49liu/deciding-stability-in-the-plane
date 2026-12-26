import Plane.PoleRaysExact
import Plane.PoleRaysGrid
import Plane.MeshUpper
import Plane.Orientation

/-! # Enumerating the compact orientation test from rational coefficient tables -/
noncomputable section
namespace Plane.Euler.Disk
open Plane.Evolution.PolynomialChart Finset
namespace Syntax
variable (S : Syntax)

private theorem sum {α : Type} [Primcodable α] {g : α → ℕ → ℕ} {n : α → ℕ}
    (hn : Primrec n) (hg : Primrec₂ g) :
    Primrec fun a => ∑ i ∈ range (n a), g a i := by
  let s (x : α) (n : ℕ) := ∑ i ∈ range n, g x i
  have hs : Primrec₂ s := by
    apply (Primrec.nat_rec (f := fun _ : α => (0:ℕ)) (.const _)
      (g := fun x z => z.2 + g x z.1)
      ((Primrec.nat_add.comp (Primrec.snd.comp .snd)
        (hg.comp .fst (Primrec.fst.comp .snd))).to₂)).of_eq
    intro x m
    induction m with
    | zero => simp [s]
    | succ m ih =>
      change _ + g x m = ∑ i ∈ range (m+1), g x i
      rw [sum_range_succ,← show _ = ∑ i ∈ range m, g x i from ih]
  exact hs.comp .id hn

private theorem base {α : Type} [Primcodable α] {r : α → ℕ} (hr : Primrec r) :
    Primrec fun x => 2*(r x+1) :=
  Primrec.nat_mul.comp (.const 2) (Primrec.succ.comp hr)

private theorem form {α : Type} [Primcodable α] {e R j : α → ℕ}
    (he : Primrec e) (hR : Primrec R) (hj : Primrec j) :
    Primrec fun x => formBound (S.index (e x)) (R x) (j x) := by
  unfold formBound
  apply sum (Primrec.succ.comp hj)
  have hb : Primrec (fun x : α × ℕ => 2*(R x.1+1)) := base (hR.comp .fst)
  have hi : Primrec (fun x : α × ℕ => S.index (e x.1) (j x.1) x.2) :=
    S.index_pr.comp ((he.comp .fst).pair ((hj.comp .fst).pair .snd))
  have hm : Primrec (fun x : α × ℕ => monomialBound (R x.1) (j x.1) x.2) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) (Net.Series.pow_pr.comp hb .snd))
      (Net.Series.pow_pr.comp hb (Primrec.nat_sub.comp (hj.comp .fst) .snd))
  exact (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) hm)
    (Primrec.nat_mul.comp (.const 2) (Net.Series.radius_pr.comp hi))).to₂

theorem bound_pr :
    Primrec (fun z : ℕ × ℕ => fieldBound (S.index z.1) (S.degree z.1) z.2) := by
  have hd : Primrec (fun z : ℕ × ℕ => S.degree z.1) := S.degree_pr.comp .fst
  have hb : Primrec (fun z : ℕ × ℕ => 2*(2*(z.2+1))) := Primrec.nat_mul.comp (.const 2) (base .snd)
  unfold fieldBound
  refine Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
    (Net.Series.pow_pr.comp hb hd)) (sum hd ?_)
  exact (S.form (Primrec.fst.comp .fst) (Primrec.snd.comp .fst)
    (Primrec.nat_add.comp (.const 1) .snd)).to₂

theorem routines : ∃ r, ∀ e, Valid grid r e (S.vector e) := by
  obtain ⟨V,hV,he⟩ := S.program
  let B (e R : ℕ) := fieldBound (S.index e) (S.degree e) R
  let A (e d i : ℕ) := Net.update d i (V (e,i))
  have hb : Primrec (fun z : ℕ × ℕ × ℕ => B z.1 z.2.1) :=
    S.bound_pr.comp (Primrec.fst.pair (Primrec.fst.comp .snd))
  have hd : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => z.2.1) := Primrec.fst.comp .snd
  have hi : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have ht : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => (z.2.1,z.2.2.1,V (z.1,z.2.2.1))) :=
    hd.pair (hi.pair (hV.comp (Primrec.fst.pair hi)))
  have ha : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => A z.1 z.2.1 z.2.2.1) := by
    simpa only [A,Function.comp_def] using Net.update_pr.comp ht
  let r : Routines :=
    ⟨fun e R M => B e R = M,fun e d i j => A e d i = j,
      (Primrec.eq.comp hb (Primrec.snd.comp .snd)).computablePred.to_re,
      (Primrec.eq.comp ha (Primrec.snd.comp (Primrec.snd.comp .snd))).computablePred.to_re⟩
  refine ⟨r,fun e => ⟨fun R => ⟨_,rfl⟩,?_,fun d _ i => ⟨_,rfl⟩,?_⟩⟩
  · rintro R M (h : B e R = M)
    rw [← h]
    exact polynomial_bounds _ _ _
  · rintro d hd i j (h : A e d i = j)
    change ‖point j - (point i + ((1:ℝ)/d) • S.vector e (point i))‖ ≤ _
    rw [← h,← he]
    have hu : point (A e d i) = point i + ((1:ℝ)/d) • point (V (e,i)) := by
      apply Complex.ext <;> simp only [A,point,Net.update_pt,Pi.add_apply,Pi.smul_apply,
        Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im]
    rw [hu,sub_self,norm_zero]
    exact sq_nonneg _

theorem entry_re :
    REPred (fun e => ∃ n : ℕ, (forward (S.degree e) (S.coeff e)).Enters 1 1 (n+1)) := by
  obtain ⟨r,hr⟩ := S.routines
  exact Orientation.entry_re (F := fun e => forward (S.degree e) (S.coeff e))
    (observations (F := S.vector) (fun e _ => solves_forward _ _) (fun e _ => hr e))

end Syntax
end Plane.Euler.Disk
