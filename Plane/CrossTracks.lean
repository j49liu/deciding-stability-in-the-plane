import Plane.CrossSeparation
import Plane.CrossHit

/-!
# Two transverse roots for each individual witness tuple

Clipping the sublevel by a distance to one target allows us to use
the intermediate value theorem twice without having to choose a
connected component of the sublevel set.
-/
noncomputable section
namespace Plane.Cross
open Scalar Real Nest Filter Topology

variable {ι : Type} [Fintype ι] {F : ℕ → (Option ι → ℝ) → ℝ} {D L e : ℕ}
  (s : Scale F D L) (hF : SineRing F)
  (hf : ∀ k, (∀ i, 0 < k i) → |F e (Penalty.lattice k)| < 1 → F e (Penalty.lattice k) = 0)

theorem path_continuous (ι : Type) [Fintype ι] (D : ℕ) :
    Continuous (path ι D) := continuous_pi fun i => continuous_step D (rank i)

theorem close_norm {t : ℝ} {k : ι → ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, |path ι D t i - Target L e k i| ≤ b) :
    ‖path ι D t - Target L e k‖ ≤ b :=
  (pi_norm_le_iff_of_nonneg hb).mpr fun i => by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using h i

def Hit (F : ℕ → (Option ι → ℝ) → ℝ) (D L e : ℕ) (k : ι → ℕ) (t : ℝ) :=
  height F D L e t = 1 ∧ Close L e D k t

include s hf

theorem improve {k : ι → ℕ} {v : ℝ} (h : Close L e D k v)
    (hv : height F D L e v ≤ 2) : ‖path ι D v - Target L e k‖ ≤ 1/4 := by
  obtain ⟨l,_,_,hl,_⟩ := near_target s hf hv
  have hd := close_norm (by norm_num) hl
  have hkl := close_eq h (l := l) (hd.trans (by norm_num))
  rwa [hkl]

theorem amplitude {v : ℝ} (hv : height F D L e v = 1) :
    1/2 ≤ |step D (len ι) v| := by
  obtain ⟨_,_,_,_,hb⟩ := near_target s hf (hv.le.trans (by norm_num))
  unfold height at hv
  by_contra! hh
  rw [abs_lt] at hh
  nlinarith

theorem signed_unique {v w : ℝ} {k : ι → ℕ}
    (hv : Hit F D L e k v) (hw : Hit F D L e k w)
    (hs : (0 ≤ step D (len ι) v ↔ 0 ≤ step D (len ι) w)) : v = w := by
  have hv' := amplitude s hf hv.1
  have hw' := amplitude s hf hw.1
  have he : 1/2 ≤ |step D (len ι) v + step D (len ι) w| := by
    rw [le_abs] at hv' hw' ⊢
    by_cases hh : 0 ≤ step D (len ι) v
    · exact Or.inl (by rcases hv' with h|h <;> linarith [hs.mp hh])
    · have := mt hs.mpr hh
      exact Or.inr (by rcases hw' with h|h <;> linarith)
  have hi := Nest.separation (H := height F D L e)
    (low_separation s hv.2 hw.2 (hv.1.le.trans (by norm_num)) (hw.1.le.trans (by norm_num))) he
  simpa [hv.1,hw.1,sub_eq_zero] using hi

include hF

theorem simple {v : ℝ} (hv : height F D L e v = 1) :
    deriv (height F D L e) v ≠ 0 := by
  have hd := height_diff hF D L e
  apply Nest.simple (hd v) (continuous_step D (len ι)) (amplitude s hf hv)
  have hv' := hv.le.trans (by norm_num : (1:ℝ) ≤ 2)
  obtain ⟨k,_,_,hk,_⟩ := near_target s hf hv'
  have hb := close_norm (by norm_num) hk
  have hc : Continuous (fun t => ‖path ι D t - Target L e k‖) :=
    ((path_continuous ι D).sub continuous_const).norm
  have h₁ : ∀ᶠ w in 𝓝 v, height F D L e w < 2 :=
    hd.continuous.continuousAt.eventually_lt continuousAt_const (by linarith)
  have h₂ : ∀ᶠ w in 𝓝 v, ‖path ι D w - Target L e k‖ < 1/2 :=
    hc.continuousAt.eventually_lt continuousAt_const (hb.trans_lt (by norm_num))
  exact (h₁.and h₂).mono fun w hw =>
    low_separation s (k := k) (hb.trans (by norm_num)) hw.2.le hv' hw.1.le

theorem two_hits (k : ι → ℕ) (hk : F e (Penalty.lattice k) = 0) (hp : ∀ i, 0 < k i) :
    ∃ a b, a < b ∧ ∀ v, Hit F D L e k v ↔ (v = a ∨ v = b) := by
  let H := height F D L e
  let r (t : ℝ) := ‖path ι D t - Target L e k‖
  let g (t : ℝ) := max (H t) (2*r t)
  have hc : Continuous g := (height_diff hF D L e).continuous.max
    (continuous_const.mul ((path_continuous ι D).sub continuous_const).norm)
  have hg {t : ℝ} (ht : g t = 1) : Hit F D L e k t := by
    have h₁ : H t ≤ 1 ∧ 2*r t ≤ 1 := max_le_iff.mp ht.le
    have hd : Close L e D k t := show r t ≤ 1/2 by linarith
    have h₂ : r t ≤ 1/4 := improve s hf hd (h₁.1.trans (by norm_num))
    have he : H t = 1 := le_antisymm h₁.1 (le_of_not_gt fun hl =>
      (max_lt_iff.mpr ⟨hl,show 2*r t < 1 by linarith⟩).ne ht)
    exact ⟨he,hd⟩
  obtain ⟨t,ht,h₀⟩ := low_hit s k hk hp
  have hd : r t ≤ 1/4 := improve s hf (k := k)
    (close_norm (k := k) (L := L) (e := e) (by norm_num) ht) (h₀.le.trans (by norm_num))
  have hg₀ : g t < 1 := max_lt_iff.mpr ⟨h₀,by linarith⟩
  let T := Target L e k none
  have hd' (u : ℝ) : |u-T| ≤ r u := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply,path_zero] using
      norm_le_pi_norm (path ι D u - Target L e k) none
  have ht' := abs_le.mp ((hd' t).trans hd)
  have hl : 1 ≤ g (T-1) := le_max_of_le_right (by
    linarith [hd' (T-1),neg_le_abs (T-1-T)])
  have hr : 1 ≤ g (T+1) := le_max_of_le_right (by
    linarith [hd' (T+1),le_abs_self (T+1-T)])
  obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc' (show T-1 ≤ t by linarith) hc.continuousOn
    (Set.mem_Icc.mpr ⟨hg₀.le,hl⟩)
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc (show t ≤ T+1 by linarith) hc.continuousOn
    (Set.mem_Icc.mpr ⟨hg₀.le,hr⟩)
  have hab : a < b :=
    (lt_of_le_of_ne ha.2 (fun he => hg₀.ne (he ▸ ha'))).trans_le hb.1
  have ha₀ := hg ha'
  have hb₀ := hg hb'
  have hne := mt (signed_unique s hf ha₀ hb₀) hab.ne
  refine ⟨a,b,hab,fun v => ⟨fun hv => ?_,?_⟩⟩
  · by_cases h : 0 ≤ step D (len ι) v ↔ 0 ≤ step D (len ι) a
    · exact Or.inl (signed_unique s hf hv ha₀ h)
    · exact Or.inr (signed_unique s hf hv hb₀ (by tauto))
  · rintro (rfl|rfl) <;> assumption

end Plane.Cross
