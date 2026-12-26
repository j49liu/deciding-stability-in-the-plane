import Plane.ChainWitness
import Plane.ChainIdealEq
import Plane.ChainIdealREWitness

/-! # Testing the first Taylor rows of a chain polynomial -/
noncomputable section
namespace Plane.Chain
open Euler Euler.Net Filter Topology

def dx (e : ℕ) (A : Poly) := diff (along e 0) A

def dy (e : ℕ) (A : Poly) := diff (fun i => (row e i).2.2) A

private def transposeRow (r : Row) : Row := (r.1, r.2.2, [])

/-- The chain evaluated at (0,x), with the second variable ignored. -/
def verticalCode (e : ℕ) : ℕ :=
  Encodable.encode (((get e).1.map transposeRow, (get e).2) : Data)

private theorem vertical_row (e i : ℕ) :
    row (verticalCode e) i = transposeRow (row e i) := by
  have he : get (verticalCode e) = ((get e).1.map transposeRow, (get e).2) := by
    simp [get, verticalCode]
  simp only [row, he, List.length_map, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (get e).1[i]? <;> rfl

theorem verticalCode_pr : Primrec verticalCode := by
  have hr : Primrec transposeRow :=
    Primrec.fst.pair ((Primrec.snd.comp .snd).pair (.const []))
  exact Primrec.encode.comp ((Primrec.list_map (g := fun _ => transposeRow)
    (Primrec.fst.comp get_pr) (hr.comp .snd).to₂).pair (Primrec.snd.comp get_pr))

theorem dx_vertical (e : ℕ) : dx (verticalCode e) = dy e := by
  have he : along (verticalCode e) 0 = fun i => (row e i).2.2 := by
    funext i
    simp [along, vertical_row, transposeRow]
  funext A
  rw [dx, he, dy]

/-- Each restricted derivative has a finite differential ideal witness. -/
def Rows (e : ℕ) (A : Poly) (a : ℕ) : Prop :=
  ∀ j < a, Witness (verticalCode e) ((dx e)^[j] A)

section
variable {α : Type} [Primcodable α] {e a : α → ℕ} {A : α → Poly}

theorem dx_pr (he : Primrec e) (hA : Primrec A) :
    Primrec (fun z => dx (e z) (A z)) :=
  diff_pr he (.const 0) hA

theorem dy_pr (he : Primrec e) (hA : Primrec A) :
    Primrec (fun z => dy (e z) (A z)) := by
  simp_rw [← dx_vertical]
  exact dx_pr (verticalCode_pr.comp he) hA

theorem rows_re (he : Primrec e) (hA : Primrec A) (ha : Primrec a) :
    REPred (fun z => Rows (e z) (A z) (a z)) := by
  unfold Rows
  apply enum_all ha
  have hz := Primrec.fst (α := α) (β := ℕ)
  have hh := Euler.pre (witness_re equal_re) ((verticalCode_pr.comp (he.comp hz)).pair
    (steps_pr (he.comp hz) (.const 0) (hA.comp hz) .snd))
  exact hh

end

variable {e : ℕ} {v : ℕ → Pt → ℝ}

private theorem System.section_deriv (h : System e v) (P : Pt → ℝ → Pt)
    (c : Pt → ℝ) (u : Pt) (D : ℕ → Poly)
    (hP : ∀ z, P z (c z) = z) (hd : ∀ z, HasDerivAt (P z) u (c z))
    (he : ∀ (i : ℕ) (r : ℕ → ℝ), u 0 * value r (row e i).2.1 +
      u 1 * value r (row e i).2.2 = value r (D i)) (A : Poly) :
    ∀ᶠ z in 𝓝 (0 : Pt), HasDerivAt (fun t => eval v A (P z t))
      (eval v (diff D A) z) (c z) := by
  have hi (i : ℕ) : ∀ᶠ z in 𝓝 (0:Pt), HasDerivAt (fun t => v i (P z t))
      (value (atPoint v z) (D i)) (c z) := by
    filter_upwards [h.equation i, (h.analytic i).eventually_analyticAt] with z hz ha
    have hh : HasFDerivAt (v i) (fderiv ℝ (v i) z) (P z (c z)) := by
      rw [hP]; exact ha.differentiableAt.hasFDerivAt
    have ht := hh.comp_hasDerivAt (c z) (hd z)
    rw [hz, he] at ht
    exact ht
  have hw (w : Word) : ∀ᶠ z in 𝓝 (0:Pt),
      HasDerivAt (fun t => Chain.word (atPoint v (P z t)) w)
        (value (atPoint v z) (termDiff D w)) (c z) := by
    induction w with
    | nil => exact Eventually.of_forall fun z => hasDerivAt_const (c z) (1:ℝ)
    | cons i w ih =>
      filter_upwards [hi i, ih] with z hh ht
      have hm := hh.mul ht
      simp only [hP] at hm
      simp only [word_cons, termDiff_cons]
      exact hm
  induction A with
  | nil => exact Eventually.of_forall fun z => hasDerivAt_const (c z) (0:ℝ)
  | cons w A ih =>
    filter_upwards [hw w, ih] with z hh ht
    simp only [eval, value_cons, diff, List.flatMap_cons, value_append]
    exact hh.add ht

private theorem section_iterate (P : Pt → ℝ → Pt) (c : Pt → ℝ) (D : Poly → Poly)
    (hP : ∀ z, P z (c z) = z) (hc : ∀ z t, c (P z t) = t)
    (hh : ∀ z t, P (P z t) = P z) (ht : ∀ z, ContinuousAt (P z) (c z))
    (hd : ∀ A, ∀ᶠ z in 𝓝 (0:Pt), HasDerivAt (fun t => eval v A (P z t))
      (eval v (D A) z) (c z)) (A : Poly) (m : ℕ) :
    ∀ᶠ z in 𝓝 (0:Pt), eval v (D^[m] A) z =
      iteratedDeriv m (fun t => eval v A (P z t)) (c z) := by
  induction m generalizing A with
  | zero => simp [hP]
  | succ m ih =>
    filter_upwards [ih (D A), eventually_eventually_nhds.mpr (hd A)] with z hz h
    have ht' : Tendsto (P z) (𝓝 (c z)) (𝓝 z) := by
      simpa only [hP] using (ht z).tendsto
    have he : deriv (fun t => eval v A (P z t)) =ᶠ[𝓝 (c z)]
        (fun t => eval v (D A) (P z t)) := by
      filter_upwards [ht'.eventually h] with t h'
      simp only [hh, hc] at h'
      exact h'.deriv
    rw [Function.iterate_succ_apply, hz, iteratedDeriv_succ', he.iteratedDeriv_eq]

theorem System.dx (h : System e v) (A : Poly) (m : ℕ) :
    ∀ᶠ z in 𝓝 (0:Pt), eval v ((Chain.dx e)^[m] A) z =
      iteratedDeriv m (fun x => eval v A ![x, z 1]) (z 0) := by
  let P (z : Pt) (x : ℝ) : Pt := ![x, z 1]
  have hP : ∀ z, P z (z 0) = z := by
    intro z; funext i; fin_cases i <;> rfl
  have hd (z : Pt) : HasDerivAt (P z) ![1,0] (z 0) := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_id' _
    · exact hasDerivAt_const _ _
  exact section_iterate P (· 0) (Chain.dx e) hP (fun _ _ => rfl) (fun _ _ => rfl)
    (fun z => (hd z).continuousAt)
    (h.section_deriv P (· 0) ![1,0] (along e 0) hP hd (by simp [along_eq])) A m

theorem System.dy (h : System e v) (A : Poly) (m : ℕ) :
    ∀ᶠ z in 𝓝 (0:Pt), eval v ((Chain.dy e)^[m] A) z =
      iteratedDeriv m (fun y => eval v A ![z 0, y]) (z 1) := by
  let P (z : Pt) (y : ℝ) : Pt := ![z 0, y]
  have hP : ∀ z, P z (z 1) = z := by
    intro z; funext i; fin_cases i <;> rfl
  have hd (z : Pt) : HasDerivAt (P z) ![0,1] (z 1) := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id' _
  exact section_iterate P (· 1) (Chain.dy e) hP (fun _ _ => rfl) (fun _ _ => rfl)
    (fun z => (hd z).continuousAt)
    (h.section_deriv P (· 1) ![0,1] (fun i => (row e i).2.2) hP hd (by simp)) A m


private def vertical : Pt →L[ℝ] Pt := ContinuousLinearMap.pi
  (![0, ContinuousLinearMap.proj 0] : Fin 2 → Pt →L[ℝ] ℝ)

private theorem vertical_apply (z : Pt) : vertical z = ![0, z 0] := by
  funext i
  fin_cases i <;> rfl

private theorem System.vertical (h : System e v) :
    System (verticalCode e) (fun i => v i ∘ Chain.vertical) := by
  refine ⟨fun i => (h.analytic i).comp_of_eq (Chain.vertical.analyticAt _) (map_zero _),
    fun i => ?_, fun i => ?_⟩
  · rw [Function.comp_apply, map_zero, h.init, initial, initial, vertical_row]
    rfl
  have ht : Tendsto Chain.vertical (𝓝 (0:Pt)) (𝓝 0) := by
    simpa using Chain.vertical.continuous.continuousAt (x := (0:Pt)) |>.tendsto
  filter_upwards [ht.eventually (h.analytic i).eventually_analyticAt,
    ht.eventually (h.equation i)] with z ha he
  intro w
  have hd := ha.differentiableAt.hasFDerivAt.comp z Chain.vertical.hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, he, vertical_apply w, vertical_row]
  simp [transposeRow, value]

private theorem vertical_iff (h : System e v) (p : Poly) :
    Witness (verticalCode e) p ↔ ∀ᶠ y in 𝓝 (0:ℝ), eval v p ![0,y] = 0 := by
  rw [witness_iff h.vertical]
  change (∀ᶠ z in 𝓝 (0:Pt), eval v p (vertical z) = 0) ↔ _
  simp_rw [vertical_apply]
  constructor
  · intro hp
    have ht : Tendsto (fun t : ℝ => (![t,0] : Pt)) (𝓝 0) (𝓝 0) := by
      have he : ray 0 = (fun t : ℝ => (![t,0] : Pt)) := by funext t; simp [ray]
      rw [← he]
      exact ray_tends 0
    exact ht.eventually hp
  · intro hp
    exact (continuousAt_apply (0 : Fin 2) (x := (0:Pt))).tendsto.eventually hp

theorem System.rows (h : System e v) (A : Poly) (a : ℕ) :
    Rows e A a ↔ ∀ᶠ y in 𝓝 (0:ℝ), ∀ j < a,
      iteratedDeriv j (fun x => eval v A ![x,y]) 0 = 0 := by
  have ht : Tendsto (fun y : ℝ => (![0,y] : Pt)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ => (![0,y] : Pt)) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_const
      · exact continuous_id
    have hz : (![0,0] : Pt) = 0 := by funext i; fin_cases i <;> rfl
    simpa only [hz] using hc.continuousAt.tendsto (x := 0)
  unfold Rows
  refine Iff.trans ?_ (eventually_all_finite (Set.finite_Iio a)).symm
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  rw [vertical_iff h]
  apply eventually_congr
  filter_upwards [ht.eventually (h.dx A j)] with y hy
  exact iff_of_eq (congrArg (· = 0) hy)

end Plane.Chain
