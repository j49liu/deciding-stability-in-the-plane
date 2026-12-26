import Plane.PadSeries
import Plane.ProbeEither

/-! # Rational Taylor programs on all multi-indices -/
noncomputable section
namespace Plane.Pad.Power
open Euler Euler.Net Scalar.Numeric

abbrev VectorCode (n : ℕ) := ℕ × (Fin n → QCode)

variable {n : ℕ}

def read (v : VectorCode n) : Pt × Extra n := (pt v.1,fun j => val (v.2 j))

structure Program (n : ℕ) where
  coeff : ℕ → Multi n → VectorCode n → Prop
  cutoff : ℕ → ℕ → ℕ → ℕ → Prop
  coeff_re : REPred (fun z : ℕ × Multi n × VectorCode n => coeff z.1 z.2.1 z.2.2)
  cutoff_re : REPred (fun z : ℕ × ℕ × ℕ × ℕ => cutoff z.1 z.2.1 z.2.2.1 z.2.2.2)

structure ExactName (p : Program n) (e : ℕ) (A : Multi n → Pt × Extra n)
    (F : Pt × Extra n → Pt × Extra n) : Prop where
  represents : ∀ x, HasSum (fun k => monomial x k • A k) (F x)
  get : ∀ k, ∃ v, p.coeff e k v
  exactCoeff : ∀ k v, p.coeff e k v → read v = A k
  stop : ∀ R d, 0 < d → ∃ N, p.cutoff e R d N
  tail : ∀ R d, 0 < d → ∀ N, p.cutoff e R d N → AbsoluteTail A R d N

private def zeroCode := Encodable.encode (natQ 0,natQ 0)

private def columns (k : Multi n) (i : Fin n) :=
  if k = unit i then negQ (natQ 10) else natQ 0

private theorem columns_pr : Primrec (columns (n := n)) :=
  Primrec.fin_curry.mpr (Primrec.ite
    (Primrec.eq.comp .fst ((Primrec.dom_finite unit).comp .snd)) (.const _) (.const _)).to₂

def compile (n : ℕ) (p : Series.Taylor) : Program n where
  coeff e k v :=
    ((k.2 = 0 ∧ p.coeff e k.1.1 k.1.2 v.1) ∨ (¬ k.2 = 0 ∧ v.1 = zeroCode)) ∧ v.2 = columns k
  cutoff e R d N := ∃ M, p.cutoff e R d M ∧ M + 2 = N
  coeff_re := by
    have hk : Primrec (fun z : ℕ × Multi n × VectorCode n => z.2.1) := Primrec.fst.comp .snd
    have hv : Primrec (fun z : ℕ × Multi n × VectorCode n => z.2.2) := Primrec.snd.comp .snd
    have hz := Primrec.eq.comp (Primrec.snd.comp hk) (.const 0)
    have h := Primrec.fst.comp hk
    have hh := pre p.coeff_re (Primrec.fst.pair ((Primrec.fst.comp h).pair
      ((Primrec.snd.comp h).pair (Primrec.fst.comp hv))))
    exact both (either (both hz.computablePred.to_re hh)
      (hz.not.and (Primrec.eq.comp (Primrec.fst.comp hv) (.const zeroCode))).computablePred.to_re)
      (Primrec.eq.comp (Primrec.snd.comp hv) (columns_pr.comp hk)).computablePred.to_re
  cutoff_re := by
    apply enum_exists
    have h := Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ × ℕ × ℕ) (β := ℕ))
    have hq := pre p.cutoff_re ((Primrec.fst.comp .fst).pair
      ((Primrec.fst.comp h).pair ((Primrec.fst.comp (Primrec.snd.comp h)).pair .snd)))
    exact both hq (Primrec.eq.comp (Primrec.nat_add.comp .snd (.const 2))
        (Primrec.snd.comp (Primrec.snd.comp h))).computablePred.to_re

theorem transfer (n : ℕ) {p : Series.Taylor} {e : ℕ} {A : ℕ × ℕ → Pt} {F : Pt → Pt}
    (h : Series.ExactName p e A F) :
    ExactName (compile n p) e (coefficients A) (field n F) := by
  refine ⟨expand n h,?_,?_,?_,?_⟩
  · intro k
    by_cases hz : k.2 = 0
    · obtain ⟨v,hv⟩ := h.get k.1.1 k.1.2
      exact ⟨(v,columns k),Or.inl ⟨hz,hv⟩,rfl⟩
    exact ⟨(zeroCode,columns k),Or.inr ⟨hz,rfl⟩,rfl⟩
  · rintro k v ⟨hv,he⟩
    apply Prod.ext
    · rcases hv with ⟨hz,hv⟩|⟨hz,hv⟩
      · simpa [read,coefficients,hz] using h.exactCoeff _ _ _ hv
      change pt v.1 = _
      rw [hv]
      have hz₀ : unpack zeroCode = (natQ 0,natQ 0) := unpack_encode _
      ext i
      fin_cases i <;> simp [coefficients,hz,hz₀]
    funext i
    by_cases hi : k = unit i <;> simp [read,he,columns,coefficients,hi]
  · intro R d hd
    obtain ⟨M,hM⟩ := h.stop R d hd
    exact ⟨_,M,hM,rfl⟩
  rintro R d hd _ ⟨M,hM,rfl⟩
  exact tail n (h.tail R d hd M hM)

/-- A single interpreter suffices for the padded families in each
dimension. Its coefficient program answers arbitrary multi-indices. -/
theorem recode (n : ℕ) (p : Series.Taylor) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e A F, Series.ExactName p e A F →
      ExactName (compile n Series.decoder) (g e) (coefficients A) (field n F) := by
  obtain ⟨g,hg,ht⟩ := Series.recode p
  exact ⟨g,hg,fun e A F h => transfer n (ht e A F h)⟩

end Plane.Pad.Power
