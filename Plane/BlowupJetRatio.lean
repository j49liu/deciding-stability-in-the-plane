import Plane.BlowupJetRatRE

/-! # Effective tests on pairs of eigenvalues -/
noncomputable section
namespace Plane.BlowupJet.Eigen
open Focal.Exact Euler

variable {α : Type} [Primcodable α] {f g : α → ℝ}

theorem le_re (hf : Value f) (hg : Value g) : REPred (fun i => f i ≤ g i) :=
  (either (hf.lt_re hg) (hf.eq_re hg)).of_eq fun _ => le_iff_lt_or_eq.symm

theorem division_re (hf : Value f) (hg : Value g) (P : ℝ → Prop)
    (hp : REPred (fun n => P (algebraicNames.val n))) :
    REPred (fun i => P (f i / g i)) := by
  let v := algebraicNames.val
  have hf' := hf.comp (Primrec.fst (α := α) (β := ℕ))
  have hg' := hg.comp (Primrec.fst (α := α) (β := ℕ))
  have hv := Known.code algebraicNames (Primrec.snd (α := α) (β := ℕ))
  have hr := both (Euler.pre hp (Primrec.snd (α := α)))
    (either (both (hg'.eq_re (Known.zero _)) (hv.eq_re (Known.zero _)))
      (both (ne_re hg' (Known.zero _)) ((hv.mul hg').eq_re hf')))
  apply (enum_exists (P := fun i n => P (v n) ∧
    ((g i = 0 ∧ v n = 0) ∨ (g i ≠ 0 ∧ v n * g i = f i))) hr).of_eq
  intro i
  constructor
  · rintro ⟨n,hp,h⟩
    rcases h with ⟨hg,hv⟩|⟨hg,hv⟩
    · rwa [hg,div_zero,← hv]
    · rwa [← (eq_div_iff hg).mpr hv]
  · intro h
    have ha : IsAlgebraic ℚ (f i / g i) := by
      rw [div_eq_mul_inv]
      exact (algebraic hf i).mul (algebraic hg i).inv
    obtain ⟨n,hn⟩ := (algebraic_range _).mpr ha
    change v n = _ at hn
    refine ⟨n,hn.symm ▸ h,?_⟩
    by_cases hz : g i = 0
    · exact .inl ⟨hz,by rw [hn,hz,div_zero]⟩
    · exact .inr ⟨hz,(eq_div_iff hz).mp hn⟩

def Test (P : ℝ → ℝ → Prop) : Prop :=
  ∀ (α : Type) [Primcodable α] {f g : α → ℝ}, Value f → Value g →
    REPred (fun i => P (f i) (g i)) ∧ REPred (fun i => ¬ P (f i) (g i))

variable {P Q : ℝ → ℝ → Prop}

theorem Test.and (hp : Test P) (hq : Test Q) : Test (fun x y => P x y ∧ Q x y) := by
  intro α _ f g hf hg
  exact ⟨both (hp α hf hg).1 (hq α hf hg).1,
    (either (hp α hf hg).2 (hq α hf hg).2).of_eq (by intro; tauto)⟩

theorem Test.not (hp : Test P) : Test (fun x y => ¬ P x y) := by
  intro α _ f g hf hg
  exact ⟨(hp α hf hg).2,(hp α hf hg).1.of_eq fun _ => not_not.symm⟩

theorem Test.swap (hp : Test P) : Test (fun x y => P y x) :=
  fun α _ {_ _} hf hg => hp α hg hf

theorem Test.lt : Test (· < ·) := by
  intro α _ f g hf hg
  exact ⟨hf.lt_re hg,(le_re hg hf).of_eq fun _ => not_lt.symm⟩

theorem Test.eq : Test (· = ·) := by
  intro α _ f g hf hg
  exact ⟨hf.eq_re hg,ne_re hf hg⟩

theorem Test.pos : Test (fun x _ => 0 < x) := by
  intro α _ f g hf hg
  exact Test.lt α (Known.zero _) hf

theorem Test.neg : Test (fun x _ => x < 0) := by
  intro α _ f g hf hg
  exact Test.lt α hf (Known.zero _)

theorem Test.zero : Test (fun x _ => x = 0) := by
  intro α _ f g hf hg
  exact Test.eq α hf (Known.zero _)

theorem Test.ratioPos : Test (fun x y => 0 < x/y) := by
  intro α _ f g hf hg
  have hn := Test.lt ℕ (Known.zero _) (Known.code algebraicNames (Primrec.id (α := ℕ)))
  exact ⟨division_re hf hg (0 < ·) hn.1,division_re hf hg (fun x => ¬ 0 < x) hn.2⟩

theorem Test.ratioRat : Test (fun x y => ¬ Irrational (x/y)) := by
  intro α _ f g hf hg
  have hn := Known.code algebraicNames (Primrec.id (α := ℕ))
  exact ⟨division_re hf hg (fun x => ¬ Irrational x) (rational_re hn),
    (division_re hf hg Irrational (irrational_re hn)).of_eq fun _ => not_not.symm⟩

def PositiveRational (x : ℝ) := ∃ q : ℚ, 0 < q ∧ x = (q:ℝ)

theorem posRat_iff (x : ℝ) : PositiveRational x ↔ 0 < x ∧ ¬ Irrational x := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨by exact_mod_cast hq,fun hi => hi ⟨q,rfl⟩⟩
  · rintro ⟨hx,hi⟩
    obtain ⟨q,rfl⟩ := not_not.mp (show ¬ ¬ x ∈ Set.range (Rat.cast : ℚ → ℝ) from hi)
    exact ⟨q,by exact_mod_cast hx,rfl⟩

def Allowed (x y : ℝ) := x ≠ y ∧ ¬ PositiveRational (x/y)

theorem Test.allowed : Test Allowed := by
  unfold Allowed
  simp only [posRat_iff]
  exact Test.and (Test.not Test.eq) (Test.not (Test.and Test.ratioPos Test.ratioRat))

theorem posRat_inv {x : ℝ} (h : PositiveRational x) : PositiveRational x⁻¹ := by
  obtain ⟨q,hq,rfl⟩ := h
  exact ⟨q⁻¹,inv_pos.mpr hq,by simp⟩

theorem Allowed.symm {x y : ℝ} (h : Allowed x y) : Allowed y x := by
  refine ⟨h.1.symm,fun hp => h.2 ?_⟩
  simpa using posRat_inv hp

end Plane.BlowupJet.Eigen
