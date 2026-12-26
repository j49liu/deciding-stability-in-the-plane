import Plane.ZoomDataGevrey

/-! # Uniform derivative tables after spatial dilation

The rational sampling point depends on both the formula index and
the grid point. Form its dilated inverse exactly before computing
enclosures for the sine expressions and the brake.
-/

noncomputable section
namespace Plane.Escape.Zoom
open Euler.Net Scalar.Numeric Filter
open Return.Focus (Evaluable)
open Approx (t)

private def sizeQ (d e : ℕ) := natQ ((1+e)^d)

private theorem sizeQ_pr (d : ℕ) : Primrec (sizeQ d) := by
  have hp : Primrec₂ (fun x n : ℕ => x^n) :=
    Primrec₂.unpaired.mp (Primrec.nat_iff.mpr Nat.Primrec.pow)
  exact natQ_pr.comp (hp.comp (Primrec.nat_add.comp (.const 1) .id) (.const d))

private theorem sizeQ_val (d e : ℕ) : val (sizeQ d e) = size d e := by
  simp [sizeQ,size]

private theorem size_eval (d : ℕ) : Evaluable (fun e _ => size d e) := by
  refine ⟨fun p => Box.pt (sizeQ d p.1),Box.pt_pr.comp ((sizeQ_pr d).comp .fst),?_,?_⟩
  · intro e i n _
    rw [← sizeQ_val]
    exact Box.pt_contains _
  · intro e i
    rw [← sizeQ_val]
    exact Box.const_converges (l := atTop (α := ℕ)) (sizeQ d e)

private def tQ (i : ℕ) :=
  let u := unpack i
  invQ (addQ (mulQ u.1 u.1) (mulQ u.2 u.2))

private theorem tQ_pr : Primrec tQ := by
  have hx := Primrec.fst.comp unpack_pr
  have hy := Primrec.snd.comp unpack_pr
  exact invQ_pr.comp (addQ_pr.comp (mulQ_pr.comp hx hx) (mulQ_pr.comp hy hy))

private theorem tQ_val (i : ℕ) : val (tQ i) = t (pt i) := by
  simp only [tQ,inv_val,add_val,mul_val,t,sq,pt_zero,pt_one]

private def imageQ (d : ℕ) (p : ℕ × ℕ) : ℕ :=
  let u := unpack p.2
  let r := invQ (sizeQ d p.1)
  Encodable.encode (mulQ r (mulQ (tQ p.2) u.1),mulQ r (mulQ (tQ p.2) u.2))

private theorem imageQ_pr (d : ℕ) : Primrec (imageQ d) := by
  have hr := invQ_pr.comp ((sizeQ_pr d).comp (Primrec.fst (α := ℕ) (β := ℕ)))
  have ht := tQ_pr.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have hu := unpack_pr.comp (Primrec.snd (α := ℕ) (β := ℕ))
  exact Primrec.encode.comp
    ((mulQ_pr.comp hr (mulQ_pr.comp ht (Primrec.fst.comp hu))).pair
      (mulQ_pr.comp hr (mulQ_pr.comp ht (Primrec.snd.comp hu))))

private theorem imageQ_pt (d e i : ℕ) :
    pt (imageQ d (e,i)) = (size d e)⁻¹ • (t (pt i) • pt i) := by
  funext j
  fin_cases j <;> simp only [imageQ,Pi.smul_apply,smul_eq_mul,Fin.zero_eta,Fin.mk_one,
    pt_zero,pt_one,unpack_encode,mul_val,inv_val,tQ_val,sizeQ_val]

variable {H : Formula} {M : ℕ}

private theorem pulled_eval (h : EscapeFamily H M) (d : ℕ) (j : Fin 2) :
    Evaluable (fun e p => pulled H M d e p j) := by
  obtain ⟨A,hA⟩ := sine_values (h.formula j)
  have hv : Evaluable (fun e p => field M H e ((size d e)⁻¹ • (t p • p)) j) := by
    have hi := (imageQ_pr d).comp (Primrec.fst.pair (Primrec.fst.comp
      (Primrec.snd (α := ℕ) (β := ℕ × ℕ))))
    refine ⟨fun q => A (q.1,imageQ d (q.1,q.2.1),q.2.2),
      hA.prim.comp (Primrec.fst.pair (hi.pair (Primrec.snd.comp .snd))),?_,?_⟩
    · intro e i n hu
      rw [← imageQ_pt]
      exact hA.sound _ _ _ hu
    · intro e i
      rw [← imageQ_pt]
      exact hA.conv e (imageQ d (e,i))
  have hc : Evaluable (fun _ _ => (2:ℝ)^M) := by
    simpa using Evaluable.nat (2^M)
  exact (hc.mul (size_eval d)).mul hv

theorem field_evaluates (h : EscapeFamily H M) (d : ℕ) (j : Fin 2) :
    ∃ A, Evaluates A (fun e p => coords (family H M d e (coords.symm p)) j) := by
  have h₁ : Evaluable (fun _ _ => 1) := by simpa using Evaluable.nat 1
  have h₂ : Evaluable (fun _ _ => 2) := by simpa using Evaluable.nat 2
  have ht := Evaluable.rational (u := t) tQ_pr tQ_val
  have hb := (h₁.sub ht.exp).exp
  have hv := pulled_eval h d
  have hx := Evaluable.coord 0
  have hy := Evaluable.coord 1
  have hd := (hx.mul (hv 0)).add (hy.mul (hv 1))
  have hr := (hx.mul hx).add (hy.mul hy)
  simp only [family_eq]
  exact hb.mul (((h₂.mul hd).mul (Evaluable.coord j)).sub (hr.mul (hv j)))

theorem field_uniform {d : ℕ} (h : EscapeFamily H M) (ha : Attractive (family H M d))
    (j : Fin 2) :
    Approx.Uniform (fun e p => coords (family H M d e (coords.symm p)) j) :=
  Approx.tabulate (Approx.damped (core_tube h d j)
    (fun e => Approx.scalar_smooth (ha.regular e) j)
    (fun e => Approx.scalar_flat (ha.regular e) (ha.flat e) j)
    (a := 1) le_rfl (fun e x _ => family_eq H M d j e x)) (field_evaluates h d j)

theorem data {d : ℕ} (h : EscapeFamily H M) (ha : Attractive (family H M d)) :
    (∀ e, Pole.OnCompact (family H M d e)) ∧
      ∀ j, Approx.Uniform (fun e p => coords (family H M d e (coords.symm p)) j) :=
  ⟨gevrey h ha,field_uniform h ha⟩

end Plane.Escape.Zoom
