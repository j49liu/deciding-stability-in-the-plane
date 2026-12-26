import Plane.PadMixed

/-! # Finite rational tables on all product cubes -/
noncomputable section
namespace Plane.Pad
open Euler.Net Scalar.Numeric
open scoped ContDiff
variable {n : ℕ}

/-- Cells are cylinders over a two-dimensional rational grid.
Their inverse images under the indicated coordinate projection cover
the whole cube, even for a one-coordinate or constant derivative. -/
def Table (i : Axis n) (g : Pt × Extra n → ℝ) (R d m : ℕ) (T : List QCode) : Prop :=
  0 < m ∧ T.length = count R 1 m ∧ ∀ x : Pt × Extra n, ‖x‖ ≤ (R:ℝ) →
    (∃ j < T.length, ‖projection i x - pt (net R 1 m j)‖ < (2:ℝ)/m) ∧
    ∀ j, ∀ hj : j < T.length, ‖projection i x - pt (net R 1 m j)‖ ≤ (2:ℝ)/m →
      |val T[j] - g x| ≤ (1:ℝ)/d

abbrev Request (n : ℕ) := ℕ × ℕ × List (Axis n) × ℕ

def Uniform (i : Axis n) (f : ℕ → Pt × Extra n → ℝ) : Prop :=
  ∃ (M : Request n → ℕ) (T : Request n → List QCode), Primrec M ∧ Computable T ∧
    ∀ (e R : ℕ) (w : List (Axis n)) (d : ℕ), 0 < d →
      Table i (mixed w (f e)) R d (M (e,R,w,d)) (T (e,R,w,d))

private theorem cylinder (i : Axis n) {f : Pt → ℝ} {R d m : ℕ} {T : List QCode}
    (h : Approx.Tabulates f R d m T) : Table i (f ∘ projection i) R d m T :=
  ⟨h.1,h.2.1,fun x hx => h.2.2 _ ((projection_norm i x).trans hx)⟩

theorem projection_uniform (i : Axis n) {f : ℕ → Pt → ℝ}
    (hs : ∀ e, ContDiff ℝ ∞ (f e)) (hf : Approx.Uniform f) :
    Uniform i (fun e => f e ∘ projection i) := by
  obtain ⟨M,T,hm,ht,h⟩ := hf
  obtain ⟨N,U,hn,hu,h₀⟩ := sine_uniform (f := fun _ _ => 0) (by simpa using
    (Sine.const (ι := Fin 2) 0))
  let q (p : Request n) : Approx.GridQuery :=
    (p.1,p.2.1,p.2.2.1.map which,p.2.2.2)
  let r (p : Request n) : Approx.GridQuery := (p.1,p.2.1,[],p.2.2.2)
  have hw : Primrec (fun p : Request n => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have hq : Primrec q := Primrec.fst.pair ((Primrec.fst.comp .snd).pair
    ((Primrec.list_map hw ((Primrec.dom_finite (which (n := n))).comp .snd).to₂).pair
      (Primrec.snd.comp (Primrec.snd.comp .snd))))
  have hr : Primrec r := Primrec.fst.pair ((Primrec.fst.comp .snd).pair
    ((Primrec.const []).pair (Primrec.snd.comp (Primrec.snd.comp .snd))))
  have hc := (uses_pr i).comp hw
  refine ⟨_,_,Primrec.cond hc (hm.comp hq) (hn.comp hr),Computable.cond hc.to_comp
    (ht.comp hq.to_comp) (hu.comp hr.to_comp),fun e R w d hd => ?_⟩
  rw [mixed_projection i (hs e)]
  cases hp : uses i w with
  | true =>
    simp only [ite_true,Bool.cond_true]
    exact cylinder i (h e R (w.map which) d hd)
  | false =>
    simp only [Bool.false_eq_true,ite_false,Bool.cond_false]
    exact cylinder i (h₀ e R [] d hd)

def SmoothName (F : ℕ → Pt × Extra n → Pt × Extra n) :=
  ∀ i, Uniform i (fun e x => component i (F e x))

theorem smooth_name (n : ℕ) {F : ℕ → Pt → Pt}
    (hs : ∀ e, ContDiff ℝ ∞ (F e))
    (hf : ∀ i, Approx.Uniform (fun e z => F e z i)) :
    SmoothName (fun e => field n (F e)) := by
  intro i
  cases i with
  | inl i =>
    exact projection_uniform (.inl i) (f := fun e z => F e z i)
      (fun e => (ContinuousLinearMap.proj i : Pt →L[ℝ] ℝ).contDiff.comp (hs e)) (hf i)
  | inr i =>
    have h : Sine (fun _ (x : Pt) => (-10:ℝ) * x 0) := by
      simpa using (Sine.const (-10)).mul (Sine.coord (0 : Fin 2))
    exact projection_uniform (.inr i) (fun e => (h.analytic e).contDiff) (sine_uniform h)

end Plane.Pad
