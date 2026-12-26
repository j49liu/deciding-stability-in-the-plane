import Plane.SlitRadius
import Plane.ChooseRayDisk

/-! # Selecting an orientation and a common disk by parallel search -/

namespace Plane.ChooseRay
open Filter Set Topology Euler Euler.Net Probe Scalar Numeric

theorem Chosen.unique {f b : Evolution ℂ} {F : ℂ → ℂ} {m n : ℕ} {s t : Bool}
    (h : Chosen f b F n s) (h' : Chosen f b F m t) : s = t := by
  let r := min (rad m) (rad n)
  have hr : 0 < r := lt_min (rad_pos m) (rad_pos n)
  have hs := h.strict r ⟨hr,min_le_right ..⟩
  have ht := h'.strict r ⟨hr,min_le_left ..⟩
  cases s <;> cases t <;> simp_all only [orient, Bool.false_eq_true, ↓reduceIte, neg_pos] <;> linarith

variable {D : ℕ → Prop} {f b : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}

theorem get_pair {A : ℕ → ℕ → Bool → Prop}
    (hA : REPred (fun z : ℕ × ℕ × Bool => A z.1 z.2.1 z.2.2))
    (hd : ∀ i, D i → ∃ p : ℕ × Bool, A i p.1 p.2) :
    ∃ w : ℕ → ℕ × Bool, (∀ i, D i → A i (w i).1 (w i).2) ∧
      Known (UnitDomain D) (fun i _ => rad (w i).1) := by
  have hq : Primrec (fun p : ℕ × Bool => rat 1 (p.1 + 1)) :=
    rat_pr.comp (.const 1) (Primrec.succ.comp .fst)
  obtain ⟨w,hw,hr⟩ := Slit.select (D := D) (α := ℕ × Bool)
    (P := fun z => A z.1 z.2.1 z.2.2) (q := fun p => rat 1 (p.1 + 1)) hA hd hq
  have hk : Known (UnitDomain D) (fun i _ => rad (w i).1) := by
    simpa only [rad,rat_val,Nat.cast_add,Nat.cast_one] using hr
  exact ⟨w,hw,hk⟩

theorem side_re {A : ℕ → ℕ → Bool → Prop}
    (hA : REPred (fun z : ℕ × ℕ × Bool => A z.1 z.2.1 z.2.2))
    (s : Bool) : REPred (fun i => ∃ n, A i n s) :=
    enum_exists (P := fun i n => A i n s)
      (Euler.pre (f := fun z : ℕ × ℕ => (z.1,z.2,s)) (P := fun z : ℕ × ℕ × Bool => A z.1 z.2.1 z.2.2) hA
        (Primrec.fst.pair (Primrec.snd.pair (.const s))))

theorem choose_disk {A : ℕ → ℕ → Bool → Prop}
    (hA : REPred (fun z : ℕ × ℕ × Bool => A z.1 z.2.1 z.2.2))
    (h : ∀ e, D e → (∀ n s, A e n s → Chosen (f e) (b e) (F e) n s) ∧
      ∃ s, ∀ᶠ n in atTop, A e n s) :
    ∃ (n : ℕ → ℕ) (s : ℕ → Bool),
      Known (UnitDomain D) (fun i _ => rad (n i)) ∧
      (∀ i, D i → Chosen (f i) (b i) (F i) (n i) (s i)) ∧
      (∀ i, D i → A i (n i) (s i)) ∧
      ∃ L R, REPred L ∧ REPred R ∧ ∀ i, D i →
        (L i ↔ s i = true) ∧ (R i ↔ s i = false) := by
  have hd (i : ℕ) (hi : D i) : ∃ p : ℕ × Bool, A i p.1 p.2 := by
    obtain ⟨s,hs⟩ := (h i hi).2
    obtain ⟨n,hn⟩ := hs.exists
    exact ⟨(n,s),hn⟩
  obtain ⟨w,hw,hk⟩ := get_pair hA hd
  have hs (i : ℕ) (hi : D i) : Chosen (f i) (b i) (F i) (w i).1 (w i).2 :=
    (h i hi).1 _ _ (hw i hi)
  have hb := side_re hA
  have he (i : ℕ) (hi : D i) (s : Bool) : (∃ n, A i n s) ↔ (w i).2 = s := by
    constructor
    · rintro ⟨n,hn⟩
      exact (hs i hi).unique ((h i hi).1 _ _ hn)
    rintro rfl
    exact ⟨_,hw i hi⟩
  exact ⟨fun i => (w i).1,fun i => (w i).2,hk,
    hs,hw,_,_,hb true,hb false,fun i hi => ⟨he i hi true,he i hi false⟩⟩

end Plane.ChooseRay
