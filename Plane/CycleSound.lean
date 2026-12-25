import Plane.CycleOpen

/-! # A successful strict test gives a whole nonzero periodic orbit -/

noncomputable section
namespace Plane.Cycle
open Set Filter Topology Evolution
open scoped ComplexConjugate

variable {f : Evolution ℂ} {F : ℂ → ℂ} {U : Set ℂ} {a b p q t : ℝ} {l : Line}

theorem derivative (hd : f.Solves F) (ht : 0 ≤ t) (hl : f.live l.1 t) :
    HasDerivAt (H f l) (speed F l.2 (f.run l.1 t)) t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    (((hd l.1 t ht hl).sub_const l.1).mul_const (conj l.2))

namespace Window
variable (h : Window f F U a b l)
include h

lemma live (ht : t ∈ Icc a b) : f.live l.1 t :=
  (h.arc _ ⟨h.pos.le.trans ht.1,ht.2⟩).1

theorem continuous : ContinuousOn (H f l) (Icc a b) :=
  cont_H.comp (f := fun t => (l,t)) (continuous_const.prodMk continuous_id).continuousOn
    fun _ ht => h.live ht

theorem root : ∃ t ∈ Icc a b, H f l t = 0 :=
  intermediate_value_Icc h.order.le h.continuous ⟨h.start.le,h.stop.le⟩

theorem mono (hd : f.Solves F) : StrictMonoOn (H f l) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.continuous
  intro t ht
  have ht' := interior_subset ht
  rw [(derivative (l := l) hd (h.pos.le.trans ht'.1) (h.live ht')).deriv]
  exact h.normal _ ht'

lemma shift (hd : f.Solves F) (ht : t ∈ Icc a b) (he : H f l t = 0) (i : Bool)
    (hs : if i then 0 < D f l t else D f l t < 0) : Shift f a b i l := by
  intro s hs'
  refine ⟨h.live hs',or_iff_not_imp_left.mpr ?_⟩
  intro h'
  have : s = t := (h.mono hd).injOn hs' ht ((not_not.mp h').trans he.symm)
  rwa [this]

end Window

lemma repeat_inside {x : ℂ} {T : ℝ} (ht : 0 < T) (he : f.run x T = x)
    (ha : ∀ t ∈ Icc 0 T, f.live x t ∧ f.run x t ∈ U) :
    ∀ t ≥ 0, f.run x t ∈ U := by
  have hn (n : ℕ) : f.live x (n*T) ∧ f.run x (n*T) = x := by
    induction n with
    | zero => simp [f.initial,f.start]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      have hl := (f.existence x (n*T) T (by positivity) ht.le).mpr
        ⟨ih.1,by rw [ih.2]; exact (ha _ (right_mem_Icc.mpr ht.le)).1⟩
      exact ⟨hl,by rw [f.evolve _ _ _ (by positivity) ht.le hl,ih.2,he]⟩
  intro t hp
  let n := ⌊t/T⌋₊
  have hlt : (n:ℝ)*T ≤ t := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hgt : t < ((n:ℝ)+1)*T := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  have hs : t-n*T ∈ Icc (0:ℝ) T := ⟨sub_nonneg.mpr hlt,by linarith⟩
  have hl := (f.existence x (n*T) _ (by positivity) hs.1).mpr
    ⟨(hn n).1,by rw [(hn n).2];exact (ha _ hs).1⟩
  have he' := f.evolve _ _ _ (by positivity) hs.1 hl
  rw [add_sub_cancel,(hn n).2] at he'
  rw [he']
  exact (ha _ hs).2

theorem Test.fixed (h : Test f F U a b p q l) (hd : f.Solves F) :
    ∃ r ∈ uIcc p q, ∃ t ∈ Icc a b, f.run (move l r).1 t = (move l r).1 := by
  by_contra! hn
  let S (i : Bool) := {r | Shift f a b i (move l r)}
  have ho (i : Bool) : IsOpen (S i) := (open_shift i).preimage (moving l)
  have hs : uIcc p q ⊆ S false ∪ S true := by
    intro r hr
    have hw := h.window _ hr
    obtain ⟨t,ht,he⟩ := hw.root
    have hne : D f (move l r) t ≠ 0 := by
      intro he'
      have hz : effect f (move l r) t = 0 := Complex.ext he' he
      exact (mul_ne_zero (sub_ne_zero.mpr (hn _ hr _ ht))
        (by simp [hw.direction] : conj (move l r).2 ≠ 0)) hz
    rcases hne.lt_or_gt with hm|hp
    · exact .inl (hw.shift hd ht he false hm)
    · exact .inr (hw.shift hd ht he true hp)
  obtain ⟨r,hr,h₁,h₂⟩ := isPreconnected_uIcc _ _ (ho false) (ho true) hs
    ⟨p,left_mem_uIcc,h.left⟩ ⟨q,right_mem_uIcc,h.right⟩
  obtain ⟨t,ht,he⟩ := (h.window _ hr).root
  have hm : D f (move l r) t < 0 := (h₁ _ ht).2.resolve_left (not_not.mpr he)
  have hp : 0 < D f (move l r) t := (h₂ _ ht).2.resolve_left (not_not.mpr he)
  exact not_le.mpr hm hp.le

theorem Test.sound (h : Test f F U a b p q l) (hd : f.Solves F) : ExistsInside f U := by
  obtain ⟨r,hr,t,ht,he⟩ := h.fixed hd
  have hw := h.window _ hr
  have hp := hw.pos.trans_le ht.1
  exact ⟨_,hw.base,⟨t,hp,hw.live ht,he⟩,
    repeat_inside hp he (fun s hs => hw.arc s ⟨hs.1,hs.2.trans ht.2⟩)⟩

theorem Detected.sound (h : Detected f F U) (hd : f.Solves F) : ExistsInside f U := by
  obtain ⟨k,hk⟩ := h
  exact Test.sound hk hd

end Plane.Cycle
