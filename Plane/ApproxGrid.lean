import Plane.ApproxMixed
import Plane.NetGrid

/-!
# Finite rational tables for mixed derivatives

The domain norm is the maximum norm. Each point of the closed cube lies
strictly inside at least one grid cell of radius twice the mesh. Every
entry whose cell contains the point gives the requested precision.
-/
noncomputable section
namespace Plane.Approx
open Euler.Net Scalar.Numeric Metric
open scoped ContDiff

abbrev GridQuery := ℕ × ℕ × List Bool × ℕ

/-- An entry can be selected by a strict distance test. The estimate also
holds on the boundaries, where several entries may be usable. -/
def Tabulates (g : Pt → ℝ) (R d m : ℕ) (T : List QCode) : Prop :=
  0 < m ∧ T.length = count R 1 m ∧ ∀ x : Pt, ‖x‖ ≤ (R:ℝ) →
    (∃ j < T.length, ‖x - pt (net R 1 m j)‖ < (2:ℝ)/m) ∧
    ∀ j, ∀ hj : j < T.length, ‖x - pt (net R 1 m j)‖ ≤ (2:ℝ)/m →
      |val T[j] - g x| ≤ (1:ℝ)/d

/-- The four inputs are the field index, cube radius, derivative word
and precision denominator. The algorithm returns the entire finite table. -/
def Uniform (f : ℕ → Pt → ℝ) : Prop :=
  ∃ (M : GridQuery → ℕ) (T : GridQuery → List QCode), Primrec M ∧ Computable T ∧
    ∀ (e R : ℕ) (w : List Bool) (d : ℕ), 0 < d →
      Tabulates (mixed w (f e)) R d (M (e,R,w,d)) (T (e,R,w,d))

private theorem tabulate_comp {α : Type} [Primcodable α]
    {N : α → ℕ} {a : α → ℕ → QCode} (hN : Primrec N) (ha : Computable₂ a) :
    Computable (fun x => (List.range (N x)).map (a x)) := by
  have hh : Computable₂ (fun x (p : ℕ × List QCode) => p.2 ++ [a x p.1]) :=
    Primrec.list_append.to_comp.comp (Computable.snd.comp .snd)
      (Primrec.list_cons.to_comp.comp (ha.comp .fst (Computable.fst.comp .snd)) (.const []))
  apply (Computable.nat_rec hN.to_comp (.const []) hh).of_eq
  intro x
  generalize N x = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,← ih]
    rfl

private def mesh (B : ℕ × ℕ × ℕ → ℕ) (q : GridQuery) :=
  (1 + 2 * B (q.1,q.2.1,1+q.2.2.1.length)) * q.2.2.2

private theorem mesh_pr {B : ℕ × ℕ × ℕ → ℕ} (hB : Primrec B) : Primrec (mesh B) := by
  have hr := Primrec.snd (α := ℕ) (β := ℕ × List Bool × ℕ)
  have hw := Primrec.snd.comp hr
  have hn := Primrec.nat_add.comp (.const 1)
    (Primrec.list_length.comp (Primrec.fst.comp hw))
  have hb := hB.comp (Primrec.fst.pair ((Primrec.fst.comp hr).pair hn))
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp (.const 1)
    (Primrec.nat_mul.comp (.const 2) hb)) (Primrec.snd.comp hw)

private def indices (M : GridQuery → ℕ) (q : GridQuery) (j : ℕ) : Query :=
  (q.1,q.2.1,net q.2.1 1 (M q) j,q.2.2.1,M q)

private theorem table_comp {M : GridQuery → ℕ} {A : Query → QCode}
    (hm : Primrec M) (ha : Computable A) :
    Computable (fun q : GridQuery =>
      (List.range (count q.2.1 1 (M q))).map fun j => A (indices M q j)) := by
  have hr : Primrec (fun q : GridQuery => q.2.1) := Primrec.fst.comp .snd
  have hw : Primrec (fun q : GridQuery => q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have hn := count_pr.comp (hr.pair ((Primrec.const 1).pair hm))
  have hi : Primrec₂ (indices M) := by
    have hp := Primrec.fst (α := GridQuery) (β := ℕ)
    have ht := net_pr.comp ((hr.comp hp).pair ((Primrec.const 1).pair
      ((hm.comp hp).pair .snd)))
    exact ((Primrec.fst.comp hp).pair ((hr.comp hp).pair (ht.pair
      ((hw.comp hp).pair (hm.comp hp))))).to₂
  exact tabulate_comp hn (ha.comp hi.to_comp)

private theorem cell_bound {f : Pt → ℝ} (hs : ContDiff ℝ ∞ f) (w : List Bool)
    {R b d m : ℕ} (hd : 0 < d) (hm : m = (1+2*b)*d)
    (hb : ∀ z : Pt, ‖z‖ ≤ (R:ℝ) → ‖iteratedFDeriv ℝ (1+w.length) f z‖ ≤ b)
    {x y : Pt} (hx : ‖x‖ ≤ (R:ℝ)) (hy : ‖y‖ ≤ (R:ℝ))
    (hxy : ‖x-y‖ ≤ (2:ℝ)/m) {q : ℝ} (hq : |q - mixed w f y| ≤ (1:ℝ)/m) :
    |q - mixed w f x| ≤ (1:ℝ)/d := by
  have hb' (z : Pt) (hz : z ∈ closedBall (0:Pt) (R:ℝ)) :
      ‖fderiv ℝ (mixed w f) z‖ ≤ b := by
    rw [← norm_iteratedFDeriv_one]
    exact (mixed_le hs w 1 z).trans (hb z (mem_closedBall_zero_iff.mp hz))
  have hl := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ((mixed_smooth hs w).differentiable (by simp)) z) hb'
    (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)
  rw [Real.norm_eq_abs,abs_sub_comm] at hl
  refine (abs_sub_le _ (mixed w f y) _).trans ((add_le_add hq
    (hl.trans (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg b)))).trans ?_)
  rw [hm]
  push_cast
  apply le_of_eq
  field_simp

theorem uniform {f : ℕ → Pt → ℝ} (hb : Bounds f) (hn : Name f) : Uniform f := by
  obtain ⟨hs,B,hB,hb⟩ := hb
  obtain ⟨A,hA,ha⟩ := hn
  refine ⟨mesh B,_,mesh_pr hB,table_comp (mesh_pr hB) hA,?_⟩
  intro e R w d hd
  let q : GridQuery := (e,R,w,d)
  let m := mesh B q
  have hm : 0 < m := Nat.mul_pos (by omega) hd
  refine ⟨hm,by simp,fun x hx => ⟨?_,?_⟩⟩
  · obtain ⟨j,hj,hh⟩ := cover R 1 m one_pos hm x (by simpa using hx)
    refine ⟨j,by simpa only [List.length_map,List.length_range] using hj,?_⟩
    exact hh.trans_lt (div_lt_div_of_pos_right one_lt_two (by positivity))
  intro j hj hxy
  have hu : j < count R 1 m := by simpa only [List.length_map,List.length_range] using hj
  have hy : ‖pt (net R 1 m j)‖ ≤ (R:ℝ) := by
    simpa using inside R 1 m one_pos hm j hu
  rw [List.getElem_map,List.getElem_range]
  exact cell_bound (hs e) w hd rfl (hb e R (1+w.length)) hx hy hxy
    (ha e R (net R 1 m j) w m hm hy)

end Plane.Approx
