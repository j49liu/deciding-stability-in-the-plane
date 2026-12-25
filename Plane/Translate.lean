import Plane.MeshODE
import Plane.NetRoutines

/-!
# Semideciding inclusion of rational closed balls in the basin

Translate a finite net by the rational center and run one Euler trial
per translated point. The error budget includes the distance from any
initial point to its nearest net point. In the reverse direction, uniform
attraction on the ball gives a common entry time with room for both errors.
-/

namespace Plane.Euler.Net
open Metric Set

/-- The denominator b is positive. Translation uses an Euler update
with unit increment and a prescribed rational displacement. -/
def BallCert (p : Routines) (e i a b : ℕ) :=
  ∃ t R M d : ℕ, p.bound e R M ∧ 0 < d ∧ 4*M ≤ d ∧ 4*B M t ≤ d ∧
    ∀ j < count a b d, ∃ k, Trial grid p e R d (t*d) (update 1 i (net a b d j)) k ∧
      ‖pt k‖ + (B M t:ℝ)/d < (1:ℝ)/4

private theorem translated (i k : ℕ) : pt (update 1 i k) = pt i + pt k := by
  simp [update_pt]

variable {F : Pt → Pt} {p : Routines} {o : Oracle} {e : ℕ}

theorem ball_spec {f : Evolution Pt} (hr : Traces f F) (hv : Valid grid p e F)
    (hs : f.LS) (ht : ∀ z, ‖z‖ < 1/4 → f.Attracted z) (i a b : ℕ) (hb : 0 < b) :
    BallCert p e i a b ↔ closedBall (pt i) ((a:ℝ)/b) ⊆ {z | f.Attracted z} := by
  constructor
  · rintro ⟨t,R,M,d,hR,hd,hm,he,h⟩ x hx
    rw [mem_closedBall,dist_eq_norm] at hx
    obtain ⟨j,hj,hxj⟩ := cover a b d hb hd (x-pt i) hx
    have hnear : ‖x - grid.pt (update 1 i (net a b d j))‖ ≤ (1:ℝ)/d := by
      change ‖x - pt _‖ ≤ _
      rw [translated,← sub_sub]
      exact hxj
    obtain ⟨k,hk,hk'⟩ := h j hj
    obtain ⟨hl,hu⟩ := check_trial hr hv hR hd hm he le_rfl hnear hk
    have ht' : ((t*d:ℕ):ℝ)*(1/d) = t := by rw [Nat.cast_mul]; field_simp
    rw [ht'] at hl hu
    apply f.attracted_of_entry (by positivity : 0 ≤ (t:ℝ)) hl
    apply ht
    change ‖f.run x t - pt k‖ ≤ _ at hu
    linarith [norm_le_norm_add_norm_sub (pt k) (f.run x t),norm_sub_rev (f.run x t) (pt k)]
  · intro h
    have hc := isCompact_closedBall (pt i) ((a:ℝ)/b)
    obtain ⟨t,hu⟩ := f.uniform_on_compact hc hs (fun x hx => h hx)
      (by norm_num : (0:ℝ) < 1/8)
    have hu' := hu t le_rfl
    obtain ⟨R,hR⟩ := cylinder hc (T := t) (f := f) (fun x hx => (hu' x hx).1)
    obtain ⟨M,hM⟩ := hv.get (R+1)
    obtain ⟨d,hd,hm,he,herr⟩ := fine M t 1 one_pos (by norm_num : (0:ℝ) < 1/16)
    simp only [one_mul] at hd hm he herr
    refine ⟨t,R+1,M,d,hM,hd,hm,he,fun j hj => ?_⟩
    let u := update 1 i (net a b d j)
    have hx : pt u ∈ closedBall (pt i) ((a:ℝ)/b) := by
      rw [mem_closedBall,dist_eq_norm,show pt u = _ from translated i (net a b d j),
        add_sub_cancel_left]
      exact inside a b d hb hd j hj
    have ht' : ((t*d:ℕ):ℝ)*(1/d) = t := by rw [Nat.cast_mul]; field_simp
    obtain ⟨k,hk,hk'⟩ := make_trial hr hv hM hd hm he le_rfl (i := u)
      (by rw [ht']; exact hR _ hx)
    rw [ht'] at hk'
    change ‖f.run (pt u) t - pt k‖ ≤ _ at hk'
    exact ⟨k,hk,by linarith [(hu' _ hx).2,norm_le_norm_add_norm_sub (f.run (pt u) t) (pt k)]⟩

private theorem each_ball_re {α : Type} [Primcodable α] (p : Routines)
    {e R d M i a b t : α → ℕ}
    (he : Primrec e) (hR : Primrec R) (hd : Primrec d) (hM : Primrec M)
    (hi : Primrec i) (ha : Primrec a) (hb : Primrec b) (ht : Primrec t) :
    REPred (fun x => ∀ j < count (a x) (b x) (d x), ∃ k,
      Trial grid p (e x) (R x) (d x) (t x*d x)
        (update 1 (i x) (net (a x) (b x) (d x) j)) k ∧
      ‖pt k‖ + (B (M x) (t x):ℝ)/(d x) < (1:ℝ)/4) := by
  apply enum_all (count_pr.comp (ha.pair (hb.pair hd)))
  apply Index.project_enumerable
  have hx : Primrec (fun y : (α × ℕ) × ℕ => y.1.1) := Primrec.fst.comp .fst
  have hj := Primrec.snd.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  have hn := net_pr.comp ((ha.comp hx).pair ((hb.comp hx).pair ((hd.comp hx).pair hj)))
  have hu := update_pr.comp ((Primrec.const 1).pair ((hi.comp hx).pair hn))
  refine both (trial_re grid p (he.comp hx) (hR.comp hx) (hd.comp hx)
    ((Primrec.nat_mul.comp ht hd).comp hx) hu .snd) ?_
  apply (Euler.pre grid.near (Primrec.snd.pair ((Primrec.const 1).pair
    ((Primrec.const 4).pair (((B_primrec.comp hM ht).comp hx).pair (hd.comp hx)))))).of_eq
  intro y
  norm_num [grid]


theorem ball_re (p : Routines) (e : ℕ) :
    REPred (fun z : ℕ × ℕ × ℕ => BallCert p e z.1 z.2.1 (z.2.2+1)) := by
  let P (z : ℕ × ℕ × ℕ) (w : ℕ × ℕ × ℕ × ℕ) :=
    let (t,R,M,d) := w
    let b := z.2.2 + 1
    p.bound e R M ∧ 0 < d ∧ 4*M ≤ d ∧ 4*B M t ≤ d ∧
      ∀ j < count z.2.1 b d, ∃ k,
        Trial grid p e R d (t*d) (update 1 z.1 (net z.2.1 b d j)) k ∧
        ‖pt k‖ + (B M t:ℝ)/d < (1:ℝ)/4
  apply (enum_exists (P := P) ?_).of_eq
  · intro z; simp only [P,BallCert,Prod.exists]
  have hx := Primrec.fst (α := ℕ × ℕ × ℕ) (β := ℕ × ℕ × ℕ × ℕ)
  have hy := Primrec.snd (α := ℕ × ℕ × ℕ) (β := ℕ × ℕ × ℕ × ℕ)
  have hi := Primrec.fst.comp hx
  have ha := Primrec.fst.comp (Primrec.snd.comp hx)
  have hb := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp hx))
  have ht := Primrec.fst.comp hy
  have hR := Primrec.fst.comp (Primrec.snd.comp hy)
  have hy' := Primrec.snd.comp (Primrec.snd.comp hy)
  have hM := Primrec.fst.comp hy'
  have hd := Primrec.snd.comp hy'
  exact conditions p (.const e) hR hM hd ht (each_ball_re p (.const e) hR hd hM hi ha hb ht)

variable (hv : Accurate o e F) (hf : LocallyLipschitz F) (hz : F 0 = 0)
    (hs : ODE.LAS F) (ht : ∀ z, ‖z‖ < 1/4 → ODE.Basin F z)

include hv hf hz hs ht

theorem compact_re :
    REPred (fun z : ℕ × ℕ × ℕ =>
      closedBall (pt z.1) ((z.2.1:ℝ)/(z.2.2+1)) ⊆ {x | ODE.Basin F x}) := by
  obtain ⟨f,hr,ho⟩ := model hf hz
  apply (ball_re (routines o) e).of_eq
  intro z
  have h := ball_spec hr (valid hv) (ho.ls.mpr hs.1) (fun x hx => (ho.basin _).mpr (ht _ hx))
    z.1 z.2.1 (z.2.2+1) (Nat.succ_pos _)
  simpa only [Nat.cast_add,Nat.cast_one,ho.basin] using h

theorem point_re : REPred (fun i => ODE.Basin F (pt i)) := by
  apply (Euler.pre (compact_re hv hf hz hs ht) (Primrec.id.pair (.const (0,0)))).of_eq
  intro i
  simp

end Plane.Euler.Net
