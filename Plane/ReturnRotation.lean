import Plane.ReturnCases
import Plane.Omission

/-!
# Analytic displacements at a linear rotation

A symbolic test needs to agree with Taylor coefficients only up to and
including the first nonzero one. This allows the usual focal recursion
to continue with arbitrary values after its first decisive test.
-/

namespace Plane.Return.Rotation
open Filter Set Topology Scalar Scalar.Machine
abbrev Series := FormalMultilinearSeries ℝ ℝ ℝ

variable {P : ℝ → ℝ} {a : ℝ} {p : Series} {n : ℕ}

def Prefix (p : Series) (n : ℕ) := ∀ i < n, p.coeff i = 0

theorem quotient {f : ℝ → ℝ} (h : HasFPowerSeriesAt f p 0) (hz : Prefix p n) :
    Tendsto (fun r => f r / r^n) (𝓝[>] (0:ℝ)) (𝓝 (p.coeff n)) := by
  let D := Function.swap (dslope (𝕜 := ℝ) (E := ℝ)) 0
  have he (i : ℕ) : p.coeff i = D^[i] f 0 := by
    have hh : (FormalMultilinearSeries.fslope^[i] p).coeff 0 = D^[i] f 0 :=
      (h.has_fpower_series_iterate_dslope_fslope i).coeff_zero 1
    rwa [FormalMultilinearSeries.coeff_iterate_fslope,zero_add] at hh
  rw [he n]
  have hc : ContinuousAt (D^[n] f) 0 :=
    (h.has_fpower_series_iterate_dslope_fslope n).continuousAt
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h0 : 0 < r := hr
  have hpow := pow_sub_smul_iterate_dslope_of_zero (f := f) (a := 0) n
    (fun k hk => (he _).symm.trans (hz k hk)) r
  rw [sub_zero,smul_eq_mul] at hpow
  exact (eq_div_iff (pow_ne_zero _ h0.ne')).mpr ((mul_comm _ _).trans hpow)

theorem choices (h : HasFPowerSeriesAt (fun r => P r - r) p 0) :
    (Near fun r => P r = r) ∨
      (∃ n, Prefix p n ∧ p.coeff n < 0) ∨ ∃ n, Prefix p n ∧ 0 < p.coeff n := by
  by_cases hz : p = 0
  · left
    rw [near_iff]
    filter_upwards [(h.locally_zero_iff.mpr hz).filter_mono nhdsWithin_le_nhds]
      with r hr using sub_eq_zero.mp hr
  have h0 : Prefix p p.order := fun _ hi =>
    FormalMultilinearSeries.coeff_eq_zero.mpr (p.apply_eq_zero_of_lt_order hi)
  have hn : p.coeff p.order ≠ 0 := mt FormalMultilinearSeries.coeff_eq_zero.mp
    (FormalMultilinearSeries.apply_order_ne_zero hz)
  exact .inr (hn.lt_or_gt.imp (fun h => ⟨_,h0,h⟩) (fun h => ⟨_,h0,h⟩))

theorem sign_tests (g : Germ P a) (h : HasFPowerSeriesAt (fun r => P r - r) p 0) :
    (LAS P ↔ ∃ n, Prefix p n ∧ p.coeff n < 0) ∧
    (¬LS P ↔ ∃ n, Prefix p n ∧ 0 < p.coeff n) := by
  have hl : (∃ n, Prefix p n ∧ p.coeff n < 0) → LAS P := by
    rintro ⟨n,hn,ht⟩
    exact g.las_iff.mpr ((leading_coefficient (quotient h hn)).1 ht)
  have hr : (∃ n, Prefix p n ∧ 0 < p.coeff n) → ¬LS P := by
    rintro ⟨n,hn,ht⟩
    rw [g.ls_iff,not_often_iff]
    exact ((leading_coefficient (quotient h hn)).2 ht).imp (fun _ h => not_le.mpr h)
  refine ⟨⟨fun hs => ?_,hl⟩,⟨fun hs => ?_,hr⟩⟩
  · rcases choices h with hc|hi|ho
    · exact ((g.accumulation hc.often).2 hs).elim
    · exact hi
    · exact (hr ho hs.1).elim
  · rcases choices h with hc|hi|ho
    · exact (hs (g.accumulation hc.often).1).elim
    · exact (hs (hl hi).1).elim
    · exact ho

theorem both_enumerable {A B : ℕ → ℕ → Prop} (ha : Enumerable A) (hb : Enumerable B) :
    Enumerable fun e n => A e n ∧ B e n := by
  obtain ⟨a,ha,ha'⟩ := bounded_matrix (p := fun x : ℕ × ℕ => A x.1 x.2) ha
  obtain ⟨b,hb,hb'⟩ := bounded_matrix (p := fun x : ℕ × ℕ => B x.1 x.2) hb
  let T (x : ℕ × ℕ) (s : ℕ) := BoundedTrace (a x) s ∧ BoundedTrace (b x) s
  have ht : PrimrecRel T := PrimrecPred.and
    (boundedTrace_primrecRel.comp (ha.comp .fst) .snd)
    (boundedTrace_primrecRel.comp (hb.comp .fst) .snd)
  apply (exists_re (P := T) (PrimrecPred.computablePred ht)).of_eq
  intro x
  change (∃ n, T x n) ↔ A x.1 x.2 ∧ B x.1 x.2
  rw [ha' x,hb' x]
  constructor
  · rintro ⟨s,hs,hs'⟩
    exact ⟨boundedTrace_sound hs,boundedTrace_sound hs'⟩
  · rintro ⟨h1,h2⟩
    obtain ⟨s,hs⟩ := (predicate_iff_exists_bound _).mp h1
    obtain ⟨t,ht⟩ := (predicate_iff_exists_bound _).mp h2
    exact ⟨max s t,boundedTrace_mono (le_max_left ..) hs,boundedTrace_mono (le_max_right ..) ht⟩

def Tests (p : Series) (Z L R : ℕ → Prop) : Prop :=
  ∀ n, Prefix p n → (Z n ↔ p.coeff n = 0) ∧
    (L n ↔ p.coeff n < 0) ∧ (R n ↔ 0 < p.coeff n)

theorem Tests.prefix {Z L R : ℕ → Prop} (h : Tests p Z L R) (n : ℕ) :
    (∀ i < n, Z i) ↔ Prefix p n := by
  constructor
  · intro hz i hi
    induction i using Nat.strong_induction_on with
    | h i ih => exact (h i (fun j hj => ih j hj (hj.trans hi))).1.mp (hz i hi)
  · intro hz i hi
    exact (h i (fun j hj => hz _ (hj.trans hi))).1.mpr (hz i hi)

theorem enumerable_signs {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → Evolution E) (D : ℕ → Prop) (P : ℕ → ℝ → ℝ) (a : ℕ → ℝ) (p : ℕ → Series)
    (s : ∀ e, D e → Section (f e) (P e) (a e))
    (h : ∀ e, D e → HasFPowerSeriesAt (fun r => P e r - r) (p e) 0)
    {Z L R : ℕ → ℕ → Prop} (hz : Enumerable Z) (hl : Enumerable L) (hr : Enumerable R)
    (ht : ∀ e, D e → Tests (p e) (Z e) (L e) (R e)) :
    ∃ A B : ℕ → Prop, REPred A ∧ REPred B ∧
      ∀ e, D e → (A e ↔ (f e).LAS) ∧ (B e ↔ ¬(f e).LS) := by
  have hp := Index.section_prefix hz
  refine ⟨_,_,Index.project_enumerable (P := fun e n => (∀ i < n, Z e i) ∧ L e n)
    (both_enumerable hp hl),
    Index.project_enumerable (P := fun e n => (∀ i < n, Z e i) ∧ R e n)
    (both_enumerable hp hr),fun e he => ?_⟩
  have hs := sign_tests (s e he).germ (h e he)
  rw [(s e he).ls_iff,(s e he).las_iff,hs.1,hs.2]
  constructor
  · apply exists_congr
    intro n
    rw [(ht e he).prefix n]
    exact and_congr_right (fun hn => (ht e he n hn).2.1)
  · apply exists_congr
    intro n
    rw [(ht e he).prefix n]
    exact and_congr_right (fun hn => (ht e he n hn).2.2)

end Plane.Return.Rotation
