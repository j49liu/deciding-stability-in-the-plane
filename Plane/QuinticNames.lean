import Plane.QuinticStability
import Plane.Rational

/-!
# Polynomial coefficients given by approximation programs

The first successful bounded simulation at stage k gives parameter
2⁻ᵏ. Precision n requires testing only stages below n. The changing
coefficient in the expanded vector field is the negative square of
the parameter, so its approximation has the same error guarantee.
-/

namespace Plane.Quintic
open Scalar Machine Scalar.Numeric Encodable Nat.Partrec Nat.Partrec.Code

local instance (e n : ℕ) : Decidable (First e n) := by unfold First; infer_instance

def dyadic (k : ℕ) : QCode := (1,0,2^k-1)

theorem dyadic_pr : Primrec dyadic := by
  have hp : Primrec (fun k : ℕ => 2^k) := by
    rw [Primrec.nat_iff]
    simpa [Nat.unpaired] using Nat.Primrec.pow.comp ((Nat.Primrec.const 2).pair Nat.Primrec.id)
  exact (Primrec.const _).pair ((Primrec.const _).pair (Primrec.nat_sub.comp hp (.const 1)))

@[simp] theorem dyadic_val (k : ℕ) : val (dyadic k) = 1 / (2:ℝ)^k := by
  simp [val,dyadic,Nat.cast_sub (by exact Nat.two_pow_pos _ : 1 ≤ 2^k)]

def approx (e : ℕ) : ℕ → QCode
  | 0 => natQ 0
  | n+1 => if First e n then dyadic n else approx e n

theorem approx_pr : Primrec₂ approx := by
  have hs : Primrec₂ (fun e : ℕ => fun p : ℕ × QCode =>
      if First e p.1 then dyadic p.1 else p.2) :=
    Primrec.ite (first_primrec.comp .fst (Primrec.fst.comp .snd))
      (dyadic_pr.comp (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)
  apply (Primrec.nat_rec (f := fun _ => natQ 0) (.const _) hs).of_eq
  intro e n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [approx]
    simpa using congrArg (fun q => if First e n then dyadic n else q) ih

theorem approx_before {e n : ℕ} (h : ∀ k < n, ¬ First e k) : approx e n = natQ 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [approx,ite_eq_right (h n (Nat.lt_succ_self _))]
    exact ih fun k hk => h k (Nat.lt_succ_of_lt hk)

theorem approx_after {e k n : ℕ} (h : First e k) (hn : k < n) : approx e n = dyadic k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [approx]
    rcases eq_or_ne k n with rfl|hne
    · exact ite_eq_left h
    · rw [ite_eq_right (fun ht => hne (first_unique h ht))]
      exact ih (by omega)

noncomputable section

open Classical in
def param (e : ℕ) : ℝ := if h : ∃ k, First e k then 1 / (2:ℝ)^Nat.find h else 0

theorem param_first {e k : ℕ} (h : First e k) : param e = 1 / (2:ℝ)^k := by
  have he : ∃ n, First e n := ⟨k,h⟩
  rw [param,dite_eq_left he,first_unique (Nat.find_spec he) h]

theorem param_ne (e : ℕ) : param e ≠ 0 ↔ Predicate e := by
  rw [halts_iff_first]
  by_cases h : ∃ k, First e k
  · obtain ⟨k,hk⟩ := h
    rw [param_first hk]
    exact ⟨fun _ => ⟨k,hk⟩,fun _ => by positivity⟩
  · simp [param,h]

theorem accuracy (e n : ℕ) :
    |val (approx e n)-param e| ≤ 1/2^n ∧
    |val (negQ (mulQ (approx e n) (approx e n)))-(-(param e)^2)| ≤ 1/2^n := by
  by_cases h : Predicate e
  · obtain ⟨k,hk⟩ := (halts_iff_first e).mp h
    rw [param_first hk,neg_val,mul_val]
    rcases lt_or_ge k n with hn|hn
    · rw [approx_after hk hn,dyadic_val]
      simp only [sq,sub_self,abs_zero]
      constructor <;> positivity
    · have hno : ∀ i < n, ¬First e i := fun i hi hh =>
        (hi.trans_le hn).ne (first_unique hh hk)
      rw [approx_before hno,nat_val,Nat.cast_zero,zero_sub,abs_neg,zero_mul,neg_zero,
        zero_sub,neg_neg,abs_of_pos (by positivity : (0:ℝ) < 1/2^k),abs_of_nonneg (sq_nonneg _)]
      have he : (1:ℝ)/2^k ≤ 1/2^n :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
      have hle : (1:ℝ)/2^k ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
      exact ⟨he,(sq_le (by positivity) hle).trans he⟩
  · have hno : ∀ i, ¬ First e i := fun i hh => h ((halts_iff_first e).mpr ⟨i,hh⟩)
    rw [approx_before (fun i _ => hno i),not_ne_iff.mp (mt (param_ne e).mp h)]
    simp

def Name (c : Code) (r : ℝ) :=
  ∀ n : ℕ, ∃ q : QCode, encode q ∈ c.eval n ∧ |val q-r| ≤ 1/2^n

theorem programs {C : Type} [Primcodable C] {f : ℕ → ℕ → C} (hf : Primrec₂ f) :
    ∃ c : ℕ → Code, Primrec c ∧ ∀ e n, encode (f e n) ∈ (c e).eval n := by
  have hp : Primrec (fun k : ℕ => encode (f k.unpair.1 k.unpair.2)) :=
    Primrec.encode.comp (hf.comp (Primrec.fst.comp .unpair) (Primrec.snd.comp .unpair))
  obtain ⟨p,hp'⟩ := exists_code.mp (Partrec.nat_iff.mp hp.to_comp)
  refine ⟨fun e => p.curry e,primrec₂_curry.comp (.const p) .id,fun e n => ?_⟩
  rw [eval_curry,hp']
  simp


theorem compile {f : ℕ → ℕ → QCode} (hf : Primrec₂ f) (r : ℕ → ℝ)
    (h : ∀ e n, |val (f e n) - r e| ≤ 1/2^n) :
    ∃ c : ℕ → Code, Primrec c ∧ ∀ e, Name (c e) (r e) := by
  obtain ⟨c,hc,he⟩ := programs hf
  exact ⟨c,hc,fun e n => ⟨f e n,he e n,h e n⟩⟩

theorem param_names : ∃ c : ℕ → Code, Primrec c ∧ ∀ e, Name (c e) (param e) :=
  compile approx_pr param (fun e n => (accuracy e n).1)

theorem linear_names : ∃ c : ℕ → Code, Primrec c ∧ ∀ e, Name (c e) (-(param e)^2) :=
  compile (f := fun e n => negQ (mulQ (approx e n) (approx e n)))
    (negQ_pr.comp (mulQ_pr.comp approx_pr approx_pr))
    (fun e => -(param e)^2) (fun e n => (accuracy e n).2)

/-- The solver is required to halt only on names of admissible inputs. -/
def Solver (P : (ℂ → ℂ) → Prop) (R : Code → ℝ → Prop) :=
  ∃ d : Code →. Bool, Partrec d ∧ ∀ c a, R c a → ∃ b ∈ d c, b = true ↔ P (field a)

def Decides (P : (ℂ → ℂ) → Prop) (r : ℝ → ℝ) :=
  Solver P (fun c a => Name c (r a))

theorem no_solver {R : Code → ℝ → Prop}
    (h : ∃ c : ℕ → Code, Primrec c ∧ ∀ e, R (c e) (param e))
    {P : (ℂ → ℂ) → Prop} (hp : ∀ a, P (field a) ↔ a ≠ 0) : ¬ Solver P R := by
  classical
  obtain ⟨c,hc,hn⟩ := h
  rintro ⟨d,hd,hs⟩
  apply predicate_not_computable
  refine ⟨inferInstance, (Partrec.comp hd hc.to_comp).of_eq ?_⟩
  intro e
  obtain ⟨b,hb,he⟩ := hs _ _ (hn e)
  have he' : b = true ↔ Predicate e := he.trans ((hp _).trans (param_ne _))
  have hbe : b = decide (Predicate e) := by
    rw [← he']
    cases b <;> simp
  subst b
  exact Part.eq_some_iff.mpr hb

theorem hard {r : ℝ → ℝ}
    (h : ∃ c : ℕ → Code, Primrec c ∧ ∀ e, Name (c e) (r (param e)))
    {P : (ℂ → ℂ) → Prop} (hp : ∀ a, P (field a) ↔ a ≠ 0) : ¬ Decides P r :=
  no_solver (R := fun c a => Name c (r a)) h hp

theorem undecidable :
    ¬ Decides ODE.LS id ∧
    ¬ Decides ODE.LS (fun a => -a^2) ∧
    ¬ Decides ODE.LAS (fun a => -a^2) ∧
    ¬ Decides ODE.GAS (fun a => -a^2) :=
  ⟨hard param_names ls_iff,hard linear_names ls_iff,
    hard linear_names las_iff,hard linear_names gas_iff⟩

end
end Plane.Quintic
