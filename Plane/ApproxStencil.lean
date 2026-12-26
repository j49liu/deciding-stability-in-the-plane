import Plane.Approx

/-! # Rational weighted lists for coordinate differences -/
noncomputable section
namespace Plane.Approx
open Euler.Net Scalar.Numeric Filter

abbrev Stencil := List (QCode × ℕ)

def axisCode (b : Bool) : ℕ :=
  if b then Encodable.encode (natQ 0, natQ 1) else Encodable.encode (natQ 1, natQ 0)

theorem axisCode_pt (b : Bool) : pt (axisCode b) = axis b := by
  cases b <;> simp only [axisCode, pt, axis, Bool.false_eq_true, ↓reduceIte,
    unpack_encode, nat_val, Nat.cast_one, Nat.cast_zero]

def advance (N : ℕ) (L : Stencil) (b : Bool) : Stencil :=
  L.map (fun p => (mulQ (natQ N) p.1, update N p.2 (axisCode b))) ++
    L.map (fun p => (negQ (mulQ (natQ N) p.1), p.2))

def stencil (N i : ℕ) (w : List Bool) := w.foldl (advance N) [(natQ 1, i)]

def applyAt (L : Stencil) (f : Pt → ℝ) (x : Pt) :=
  (L.map fun p => val p.1 * f (pt p.2 + x)).sum

theorem applyAt_advance (N : ℕ) (L : Stencil) (b : Bool) (f : Pt → ℝ) (x : Pt) :
    applyAt (advance N L b) f x =
    N * (applyAt L f (x + ((1:ℝ)/N) • axis b) - applyAt L f x) := by
  induction L with
  | nil => simp [advance, applyAt]
  | cons p L ih =>
    simp only [applyAt, advance, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, neg_val, mul_val, nat_val, update_pt, axisCode_pt] at ih ⊢
    rw [add_right_comm (pt p.2) _ x, add_assoc (pt p.2)]
    linarith

def enclosure (A : Evaluation) (e n : ℕ) (L : Stencil) :=
  L.foldr (fun p q => Box.add (Box.mul (Box.pt p.1) (A (e,p.2,n))) q) (Box.pt (natQ 0))

theorem enclosure_sound {A : Evaluation} {f : ℕ → Pt → ℝ} (ha : Evaluates A f)
    (e n : ℕ) (L : Stencil) (h : Box.Valid (enclosure A e n L)) :
    Box.Contains (enclosure A e n L) (applyAt L (f e) 0) := by
  induction L with
  | nil => simpa [applyAt, enclosure] using Box.pt_contains (natQ 0)
  | cons p L ih =>
    change Box.Valid (Box.add (Box.mul (Box.pt p.1) (A (e,p.2,n))) (enclosure A e n L)) at h
    simp only [Box.Valid, Box.add, Box.mul, Box.pt, Bool.and_eq_true, true_and] at h
    simpa only [enclosure, List.foldr_cons, applyAt, List.map_cons, List.sum_cons, add_zero]
      using ((Box.pt_contains p.1).mul (ha.sound e p.2 n h.1)).add (ih h.2)

theorem enclosure_conv {A : Evaluation} {f : ℕ → Pt → ℝ} (ha : Evaluates A f)
    (e : ℕ) (L : Stencil) :
    Box.Converges (fun n => enclosure A e n L) atTop (applyAt L (f e) 0) := by
  induction L with
  | nil => simpa [applyAt, enclosure] using Box.const_converges (l := atTop (α := ℕ)) (natQ 0)
  | cons p L ih =>
    simpa only [enclosure, List.foldr_cons, applyAt, List.map_cons, List.sum_cons, add_zero]
      using ((Box.const_converges _).mul (ha.conv e p.2)).add ih

section
variable {α : Type} [Primcodable α] {N e i n : α → ℕ} {L : α → Stencil}
  {w : α → List Bool} {b : α → Bool}

theorem advance_pr (hN : Primrec N) (hL : Primrec L) (hb : Primrec b) :
    Primrec (fun z => advance (N z) (L z) (b z)) := by
  have hq : Primrec (fun z => axisCode (b z)) :=
    Primrec.ite (Primrec.eq.comp hb (.const true)) (.const _) (.const _)
  have ht := Primrec.snd (α := α) (β := QCode × ℕ)
  have hc := mulQ_pr.comp (natQ_pr.comp (hN.comp .fst)) (Primrec.fst.comp ht)
  have hi := update_pr.comp ((hN.comp .fst).pair ((Primrec.snd.comp ht).pair (hq.comp .fst)))
  exact Primrec.list_append.comp (Primrec.list_map hL (hc.pair hi).to₂)
    (Primrec.list_map hL ((negQ_pr.comp hc).pair (Primrec.snd.comp ht)).to₂)

theorem stencil_pr (hN : Primrec N) (hi : Primrec i) (hw : Primrec w) :
    Primrec (fun z => stencil (N z) (i z) (w z)) :=
  Primrec.list_foldl (h := fun z p => advance (N z) p.1 p.2) hw
    (Primrec.list_cons.comp ((Primrec.const (natQ 1)).pair hi) (.const []))
    (advance_pr (hN.comp .fst) (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂

set_option maxHeartbeats 500000 in
theorem enclosure_pr {A : Evaluation} (ha : Primrec A) (he : Primrec e)
    (hn : Primrec n) (hL : Primrec L) :
    Primrec (fun z => enclosure A (e z) (n z) (L z)) := by
  have hp := Primrec.fst.comp (Primrec.snd (α := α) (β := (QCode × ℕ) × Box))
  have ht := ha.comp ((he.comp .fst).pair ((Primrec.snd.comp hp).pair (hn.comp .fst)))
  exact Primrec.list_foldr (h := fun z p =>
    Box.add (Box.mul (Box.pt p.1.1) (A (e z,p.1.2,n z))) p.2) hL (.const (Box.pt (natQ 0)))
    (Box.add_pr.comp (Box.mul_pr.comp (Box.pt_pr.comp (Primrec.fst.comp hp)) ht)
      (Primrec.snd.comp .snd)).to₂

end
end Plane.Approx
