import Plane.ProbeValue

namespace Plane.Probe
open Euler Euler.Net Scalar Numeric Set Metric Filter Topology
abbrev Ball := QCode × QCode
def bx (u : Ball) : Box := (u.1,u.2,true)
theorem bx_pr : Primrec bx := Primrec.fst.pair (Primrec.snd.pair (.const _))

theorem fine (x : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ u : Ball, |x - val u.1| < val u.2 ∧ val u.2 < ε := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  have hd : 0 < val (rat 1 (n+1)) := by simp; positivity
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp dense ![x,0] _ hd
  rw [dist_eq_norm,norm_point,max_lt_iff] at hi
  exact ⟨((unpack i).1,rat 1 (n+1)),hi.1,by simpa using hn⟩

variable {α : Type} [Primcodable α] {D : Region α} {f g : α → Pt → ℝ}

theorem Known.op {L : ℝ → ℝ → ℝ} {B : Box → Box → Box} (hb : Primrec₂ B)
    (hs : ∀ {u v : Box} {x y}, Box.Contains u x → Box.Contains v y → Box.Contains (B u v) (L x y))
    (hc : ∀ x y ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u v : Box,
      Box.Contains u x → Box.Contains v y → val u.2.1 < δ → val v.2.1 < δ → val (B u v).2.1 < ε)
    (hf : Known D f) (hg : Known D g) : Known D (fun a x => L (f a x) (g a x)) := by
  let A (a : α) (p : Ball × Ball) (x : Pt) := |f a x - val p.1.1| < val p.1.2 ∧
    |g a x - val p.2.1| < val p.2.2
  have hl := Primrec.fst.comp (Primrec.snd (α := α) (β := Ball × Ball))
  have hr := Primrec.snd.comp (Primrec.snd (α := α) (β := Ball × Ball))
  have ht := (hf.ball .fst (Primrec.fst.comp hl) (Primrec.snd.comp hl)).and
    (hg.ball .fst (Primrec.fst.comp hr) (Primrec.snd.comp hr))
  refine Known.approx (A := A) ht (hb.comp (bx_pr.comp hl) (bx_pr.comp hr)) ?_ ?_
  · exact fun a x _ p h => hs h.1.le h.2.le
  intro a x _ ε he
  obtain ⟨δ,hd,h⟩ := hc (f a x) (g a x) ε he
  obtain ⟨u,hu,hu'⟩ := fine (f a x) hd
  obtain ⟨v,hv,hv'⟩ := fine (g a x) hd
  exact ⟨(u,v),⟨hu,hv⟩,h (bx u) (bx v) hu.le hv.le hu' hv'⟩

theorem Known.add (hf : Known D f) (hg : Known D g) : Known D (fun a x => f a x + g a x) :=
  Known.op Box.add_pr Box.Contains.add (by
    intro x y ε he
    exact ⟨ε/2,half_pos he,fun u v _ _ hu hv => by simp only [Box.add,add_val]; linarith⟩) hf hg

theorem Known.mul (hf : Known D f) (hg : Known D g) : Known D (fun a x => f a x * g a x) :=
  Known.op Box.mul_pr Box.Contains.mul (by
    intro x y ε he
    let K := |x| + |y| + 4
    have hk : 0 < K := by unfold K; positivity
    refine ⟨min 1 (ε/K),lt_min one_pos (div_pos he hk),fun u v hu hv hu' hv' => ?_⟩
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu'
    obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hv'
    have hr (a : Box) (z : ℝ) (h : Box.Contains a z) : |val a.1| ≤ |z| + val a.2.1 := by
      unfold Box.Contains at h
      rw [abs_sub_comm] at h
      linarith [abs_sub_abs_le_abs_sub (val a.1) z]
    simp only [Box.mul,add_val,mul_val,abs_val]
    have h₅ := mul_le_mul_of_nonneg_right (hr u x hu) hv.nonneg
    have h₆ := mul_le_mul_of_nonneg_left (hr v y hv) hu.nonneg
    have h₇ := mul_lt_mul_of_pos_left h₄ (by positivity : 0 < |x| + 1)
    have h₈ := mul_lt_mul_of_pos_right h₂ (by positivity : 0 < |y| + 3)
    have heq : ε/K*(|x|+|y|+4) = ε := div_mul_cancel₀ _ hk.ne'
    nlinarith [hu.nonneg,hv.nonneg]) hf hg

end Plane.Probe
