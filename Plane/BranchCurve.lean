import Plane.BranchSeries
import Plane.FoliateCodeRE
import Plane.FoliateSign

/-! # Computing Taylor coefficients along a simple implicit graph -/
noncomputable section
namespace Plane.Branch
open Filter Topology Euler Euler.Net AlgebraicSeries BlowupJet Foliate
open Focal.Exact (Known)
open Resolve (Jet Expansion)

def Coeff (g : Isolates.Graph) (e n b : ℕ) :=
  ∃ T u, Isolates.Valid g e (n+n) T ∧ Curve.Powers u n ∧ Curve.entry u 1 0 = 0 ∧
    (∀ i < n+1, Curve.value (read T) 1 u 1 i = 0) ∧
    Curve.value (read T) 1 u 0 n = Isolates.Level.read b

variable {g : Isolates.Graph}

theorem coeff_re (hg : Isolates.Enumerable g) {α : Type} [Primcodable α]
    {e n b : α → ℕ} (he : Primrec e) (hn : Primrec n) (hb : Primrec b) :
    REPred (fun z => Coeff g (e z) (n z) (b z)) := by
  unfold Coeff
  apply enum_exists
  apply enum_exists
  have hp := Primrec.fst (α := α × ℕ) (β := ℕ)
  have hx := Primrec.fst.comp hp
  have hT := Primrec.snd.comp hp
  have hu := Primrec.snd (α := α × ℕ) (β := ℕ)
  have hm := hn.comp hx
  apply both (table_re hg (he.comp hx) (Primrec.nat_add.comp hm hm) hT)
  apply both (Curve.powers_re hu hm)
  apply both ((Curve.entry_known hu (.const 1) (.const 0)).eq_re (Known.zero _))
  apply both
  · apply enum_all (Primrec.succ.comp hm)
    exact (Curve.value_known (hT.comp .fst) (Known.one _) (hu.comp .fst) 1 .snd).eq_re
      (Known.zero _)
  exact (Curve.value_known hT (Known.one _) hu 0 hm).eq_re (Known.code _ (hb.comp hx))

variable {e : ℕ} {J : Jet} {F : Pt → Pt} {ψ : ℝ → ℝ}

private theorem match_coeff (hf : Expansion J F) (hp : AnalyticAt ℝ ψ 0) (hp0 : ψ 0 = 0)
    {n : ℕ} {q : Polynomial ℝ} (hq : q.coeff 0 = 0)
    (h : Sign.Vanish (n+1) (fun x => q.eval x - ψ x)) (k : Fin 2) {i : ℕ} (hi : i ≤ n) :
    PowerSeries.coeff i (jet (fun x => F ![x,ψ x] k)) = curveCoeff J 1 q k i := by
  have hd := h.graph hf 1 hp hp0 (Sign.poly_analytic q)
    (by simpa only [Polynomial.coeff_zero_eq_eval_zero] using hq) k i (Nat.lt_succ_of_le hi)
  rw [Sign.curve_deriv hf one_ne_zero hq] at hd
  simp only [Sign.arc, one_mul] at hd
  rw [jet_coeff, ← hd, mul_div_cancel_left₀ _ (by positivity)]

private theorem coeff_sound (he : Coefficients g e J) (hf : Expansion J F)
    (hp : AnalyticAt ℝ ψ 0) (hp0 : ψ 0 = 0)
    (hv : ∀ᶠ x in 𝓝 (0:ℝ), F ![x,ψ x] 1 = 0) (hn : J (0,1) 1 ≠ 0)
    {n b : ℕ} (h : Coeff g e n b) :
    PowerSeries.coeff n (jet (fun x => F ![x,ψ x] 0)) = Isolates.Level.read b := by
  obtain ⟨T,u,hT,hu,hz,hy,hb⟩ := h
  let q := Curve.polynomial u n
  have hq : q.coeff 0 = 0 := hu.matches.zero.symm.trans hz
  have hq0 : q.eval 0 = 0 := by rwa [← Polynomial.coeff_zero_eq_eval_zero]
  have hzero : Sign.Vanish (n+1) (fun x => F (Sign.arc 1 q.eval x) 1) := by
    apply (Sign.vanish_iff (Sign.along hf 1 (Sign.poly_analytic q) hq0 1)).mpr
    intro i hi
    have hi' := Nat.le_of_lt_succ hi
    rw [Sign.curve_deriv hf one_ne_zero hq, ← hu.matches.value J 1 1 hi',
      ← Curve.value_read he hT 1 hi', hy i hi, mul_zero]
  have hv' : ∀ᶠ x in 𝓝 (0:ℝ), F (Sign.arc 1 ψ x) 1 = 0 := by
    simpa only [Sign.arc,one_mul] using hv
  have h := hzero.back hf hp hp0 (Sign.poly_analytic q) hq0 hv' hn
  rw [match_coeff hf hp hp0 hq h 0 le_rfl, ← hu.matches.value J 1 0 le_rfl,
    ← Curve.value_read he hT 0 le_rfl, hb]


theorem coeff_exists (he : Coefficients g e J) (hf : Expansion J F)
    (hp : AnalyticAt ℝ ψ 0) (hp0 : ψ 0 = 0)
    (hv : ∀ᶠ x in 𝓝 (0:ℝ), F ![x,ψ x] 1 = 0) (hn : J (0,1) 1 ≠ 0)
    (n : ℕ) : ∃ b, Coeff g e n b := by
  obtain ⟨q,hq,h⟩ := Sign.approx hp hp0 n
  have hz : jet (fun x => F ![x,ψ x] 1) = 0 := by
    apply (jet_zero _).mpr hv
    simpa only [Sign.arc,one_mul] using Sign.along hf 1 hp hp0 1
  have hy (i : ℕ) (hi : i ≤ n) : curveCoeff J 1 q 1 i = 0 := by
    rw [← match_coeff hf hp hp0 hq h 1 hi, hz, map_zero]
  obtain ⟨u,hu⟩ := Curve.matches_exists (Curve.forced he hn isAlgebraic_one hq hy)
  obtain ⟨T,hT⟩ := table_exists he (n+n)
  obtain ⟨c,_,hc⟩ := Curve.value_known (Primrec.const (α := ℕ) T)
    (Known.one _) (.const u) 0 (.const n)
  refine ⟨c 0,T,u,hT,hu.powers,hu.zero.trans hq,?_,(hc 0).symm⟩
  intro i hi
  have hi' := Nat.le_of_lt_succ hi
  rw [Curve.value_read he hT 1 hi', hu.value J 1 1 hi', hy i hi']

theorem coeff_iff (he : Coefficients g e J) (hf : Expansion J F)
    (hp : AnalyticAt ℝ ψ 0) (hp0 : ψ 0 = 0)
    (hv : ∀ᶠ x in 𝓝 (0:ℝ), F ![x,ψ x] 1 = 0) (hn : J (0,1) 1 ≠ 0)
    (n b : ℕ) : Coeff g e n b ↔
    PowerSeries.coeff n (jet (fun x => F ![x,ψ x] 0)) = Isolates.Level.read b := by
  refine ⟨coeff_sound he hf hp hp0 hv hn, fun hb => ?_⟩
  obtain ⟨a,ha⟩ := coeff_exists he hf hp hp0 hv hn n
  have hab := (coeff_sound he hf hp hp0 hv hn ha).symm.trans hb
  obtain ⟨T,u,hT,hu,hz,hy,hc⟩ := ha
  exact ⟨T,u,hT,hu,hz,hy,hc.trans hab⟩

end Plane.Branch
