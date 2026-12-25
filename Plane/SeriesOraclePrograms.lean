import Plane.SeriesOracleCoeffs

/-!
# Compiling a scalar Taylor program to an exact planar name

The linear rotation adds two singleton coefficients. The two radial
components use the same block cutoff, computed at one extra bit of
precision to pay for the sum of their absolute tails.
-/

noncomputable section
namespace Plane.Euler.Net.Series
open Plane.Jet Plane.Interpolation

abbrev Query := Binomial.Query ℕ

variable {f : ℕ → Fn} {a : ℕ → ℝ → ℝ}

theorem coeffs_pr (h : TaylorData f) :
    ∃ c : Query → ℕ, Primrec c ∧ ∀ q, pt (c q) = coeffs (f q.1) q.2 := by
  have hx := Binomial.query h
  have hy := hx.comp (u := fun q : Query => (q.1,q.2.2,q.2.1))
    (Primrec.fst.pair ((Primrec.snd.comp .snd).pair (Primrec.fst.comp .snd)))
  have hd (p : Pair) : Exact (fun q : Query => if q.2 = p then (1:ℂ) else 0) :=
    Exact.branch (Primrec.eq.comp .snd (.const p)) Exact.one Exact.zero
  obtain ⟨u,hu,eu⟩ := hx.add (hd (0,1)).neg
  obtain ⟨v,hv,ev⟩ := hy.add (hd (1,0))
  refine ⟨fun q => Encodable.encode (u q,v q),Primrec.encode.comp (hu.pair hv),?_⟩
  intro q
  funext i
  fin_cases i
  · simp only [Fin.zero_eta,pt_zero,unpack_encode,coeffs,Matrix.cons_val_zero]
    simpa only [readQ,Complex.ofReal_re,Complex.add_re,Complex.neg_re,apply_ite Complex.re,
      Complex.one_re,Complex.zero_re,sub_eq_add_neg] using congrArg Complex.re (eu q)
  · simp only [Fin.mk_one,pt_one,unpack_encode,coeffs,Matrix.cons_val_one,Matrix.cons_val_zero]
    simpa only [readQ,Complex.ofReal_re,Complex.add_re,apply_ite Complex.re,
      Complex.one_re,Complex.zero_re] using congrArg Complex.re (ev q)

private theorem graph {u : Query → ℕ} (hu : Primrec u) :
    REPred (fun z : ℕ × ℕ × ℕ × ℕ => u (z.1,z.2.1,z.2.2.1) = z.2.2.2) :=
  (Primrec.eq.comp (hu.comp (Primrec.fst.pair ((Primrec.fst.comp .snd).pair
    (Primrec.fst.comp (Primrec.snd.comp .snd)))))
    (Primrec.snd.comp (Primrec.snd.comp .snd))).computablePred.to_re

def of_functions {c b : Query → ℕ} (hc : Primrec c) (hb : Primrec b) : Taylor where
  coeff e i j u := c (e,i,j) = u
  cutoff e R d N := b (e,R,d) = N
  coeff_re := graph hc
  cutoff_re := graph hb

theorem names (h : TaylorData f) (he : ∀ e s, (a e s : ℂ) = f e s) :
    ∃ p : Taylor, ∀ e, ExactName p e (coeffs (f e)) (cart (a e)) := by
  obtain ⟨c,hc,hc'⟩ := coeffs_pr h
  obtain ⟨b,hb,hb'⟩ := Binomial.tail h
  have hd : Primrec (fun z : Query => 2*(b (z.1,z.2.1,z.2.2+1)+1)) :=
    Primrec.nat_mul.comp (.const 2) (Primrec.succ.comp (hb.comp
      (Primrec.fst.pair ((Primrec.fst.comp .snd).pair
        (Primrec.succ.comp (Primrec.snd.comp .snd))))))
  refine ⟨of_functions hc hd,fun e => ?_⟩
  constructor
  · exact cart_expands (h.entire e) (fun R => ⟨_,hb' e R 1 _ le_rfl⟩) (he e)
  · exact fun _ _ => ⟨_,rfl⟩
  · rintro i j _ rfl
    exact hc' (e,i,j)
  · exact fun _ _ _ => ⟨_,rfl⟩
  · rintro R d _ _ rfl
    exact cart_tail (hb' e R (d+1) _ le_rfl)

end Plane.Euler.Net.Series
