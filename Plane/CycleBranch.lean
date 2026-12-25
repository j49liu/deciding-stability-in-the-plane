import Plane.CycleWindow

/-! # Actual return branches through a periodic point -/

noncomputable section
namespace Plane.Cycle
open Set Filter Topology Evolution
open scoped ComplexConjugate

variable {f : Evolution ℂ} {F : ℂ → ℂ} {U : Set ℂ} {a b T : ℝ} {l : Line} {x : ℂ}

@[simp] lemma move_zero (l : Line) : move l 0 = l := by simp [move]

structure Branch (f : Evolution ℂ) (l : Line) (T : ℝ) where
  time : ℝ → ℝ
  zero : time 0 = T
  continuous : ContinuousAt time 0
  hits : ∀ᶠ r in 𝓝 (0:ℝ), f.live (move l r).1 (time r) ∧ H f (move l r) (time r) = 0

lemma line_limit (l : Line) : Tendsto (move l) (𝓝 0) (𝓝 l) := by
  simpa using (moving l).tendsto 0

lemma Window.near (h : Window f F U a b l) (hc : Continuous F) (hu : IsOpen U) :
    ∀ᶠ r in 𝓝 (0:ℝ), Window f F U a b (move l r) :=
  (line_limit l).eventually ((open_window hc hu).eventually_mem h)

lemma height_event {V : Set ℝ} (t : ℝ) (ht : f.live l.1 t) (ho : IsOpen V)
    (hv : H f l t ∈ V) : ∀ᶠ r in 𝓝 (0:ℝ), H f (move l r) t ∈ V := by
  have hh : IsOpen {w : Line × ℝ | f.live w.1.1 w.2 ∧ H f w.1 w.2 ∈ V} :=
    cont_H.isOpen_inter_preimage open_domain ho
  have hv' := hh.preimage (show Continuous (fun m : Line => (m,t)) from
    continuous_id.prodMk continuous_const)
  exact ((line_limit l).eventually (hv'.eventually_mem ⟨ht,hv⟩)).mono fun _ hu => hu.2

theorem Window.branch (h : Window f F U a b l) (hc : Continuous F) (hu : IsOpen U)
    (hd : f.Solves F) (hT : T ∈ Ioo a b) (he : f.run l.1 T = l.1) :
    Nonempty (Branch f l T) := by
  classical
  let τ (r : ℝ) := if hw : Window f F U a b (move l r) then hw.root.choose else T
  have ht : ∀ᶠ r in 𝓝 (0:ℝ), τ r ∈ Icc a b ∧ H f (move l r) (τ r) = 0 := by
    filter_upwards [h.near hc hu] with r hr
    unfold τ
    rw [dite_eq_left hr]
    exact hr.root.choose_spec
  have hz : τ 0 = T := by
    have ht' := ht.self_of_nhds
    rw [move_zero] at ht'
    exact (h.mono hd).injOn ht'.1 (Ioo_subset_Icc_self hT)
      (ht'.2.trans (by simp [H,effect,he]))
  refine ⟨⟨τ,hz,?_,?_⟩⟩
  · rw [ContinuousAt,hz]
    apply tendsto_def.mpr
    intro S hS
    obtain ⟨u,v,huv,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem hS (isOpen_Ioo.mem_nhds hT))
    obtain ⟨s,hus,hs⟩ := exists_between huv.1
    obtain ⟨t,ht',htv⟩ := exists_between huv.2
    have h₁ := (hsub (show s ∈ Ioo u v from ⟨hus,hs.trans huv.2⟩)).2
    have h₂ := (hsub (show t ∈ Ioo u v from ⟨huv.1.trans ht',htv⟩)).2
    have h₁' := Ioo_subset_Icc_self h₁
    have h₂' := Ioo_subset_Icc_self h₂
    have h₀ := Ioo_subset_Icc_self hT
    have heq : H f l T = 0 := by simp [H,effect,he]
    have hs' : H f l s < 0 := ((h.mono hd) h₁' h₀ hs).trans_eq heq
    have ht'' : 0 < H f l t := heq.symm.trans_lt ((h.mono hd) h₀ h₂' ht')
    filter_upwards [ht,h.near hc hu,
      height_event _ (h.live h₁') isOpen_Iio hs',
      height_event _ (h.live h₂') isOpen_Ioi ht''] with r hr hw hr₁ hr₂
    have hlt : s < τ r := (hw.mono hd).lt_iff_lt h₁' hr.1 |>.mp (hr₁.trans_eq hr.2.symm)
    have hgt : τ r < t := (hw.mono hd).lt_iff_lt hr.1 h₂' |>.mp (hr.2.trans_lt hr₂)
    exact (hsub ⟨hus.trans hlt,hgt.trans htv⟩).1
  · filter_upwards [h.near hc hu,ht] with r hw hr
    exact ⟨hw.live hr.1,hr.2⟩

namespace Branch

variable (s : Branch f l T)

def P (r : ℝ) := r + D f (move l r) (s.time r) / ‖l.2‖^2

lemma fixed (he : f.run l.1 T = l.1) : s.P 0 = 0 := by
  simp [P,s.zero,D,effect,he]

lemma inside (ht : T ∈ Ioo a b) : ∀ᶠ r in 𝓝 (0:ℝ), s.time r ∈ Icc a b :=
  s.continuous.tendsto.eventually (Icc_mem_nhds (by rw [s.zero];exact ht.1)
    (by rw [s.zero];exact ht.2))

lemma hit (hv : l.2 ≠ 0) :
    ∀ᶠ r in 𝓝 (0:ℝ), f.run (move l r).1 (s.time r) = (move l (s.P r)).1 := by
  filter_upwards [s.hits] with r hr
  have he : ((D f (move l r) (s.time r)):ℂ) = effect f (move l r) (s.time r) :=
    Complex.ext rfl (by exact hr.2.symm)
  have hnorm : ((‖l.2‖:ℂ)^2) = l.2 * conj l.2 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]; push_cast; rfl
  apply mul_right_cancel₀ (show conj l.2 ≠ 0 by simp [hv])
  simp only [P,move,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_pow] at he ⊢
  rw [he]
  simp only [effect]
  rw [hnorm]
  have hc : conj l.2 ≠ 0 := by simp [hv]
  field_simp
  ring

end Branch

end Plane.Cycle
