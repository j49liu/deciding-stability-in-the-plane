import Plane.MarkPull

/-! # Adjoining the coordinate letters to a finite chain -/
noncomputable section
namespace Plane.Chain
open Euler.Net Filter Topology
open Isolates.Level (read)
open Focal.Exact (algebraicNames)

private def zeroName := (algebraicNames.rat 0).choose
private def first : Row := (zeroName,[[]],[])
private def second : Row := (zeroName,[],[[]])
private def raiseRow (r : Row) : Row := (r.1, upTwo r.2.1, upTwo r.2.2)

def pad (e : ℕ) : ℕ :=
  let t := get e
  Encodable.encode (first :: second :: t.1.map raiseRow,upTwo t.2.1,upTwo t.2.2)

theorem pad_pr : Primrec pad := by
  have h : Primrec raiseRow := .pair .fst
    ((upTwo_pr.comp (Primrec.fst.comp .snd)).pair (upTwo_pr.comp (Primrec.snd.comp .snd)))
  have hr := Primrec.list_map (g := fun _ => raiseRow) (Primrec.fst.comp get_pr)
    (h.comp .snd).to₂
  have hy := Primrec.list_cons.comp (.const first) (Primrec.list_cons.comp (.const second) hr)
  exact Primrec.encode.comp (hy.pair
    ((upTwo_pr.comp (Primrec.fst.comp (Primrec.snd.comp get_pr))).pair
      (upTwo_pr.comp (Primrec.snd.comp (Primrec.snd.comp get_pr)))))

private theorem pad_get (e : ℕ) :
    get (pad e) = (first :: second :: (get e).1.map raiseRow,
      upTwo (get e).2.1,upTwo (get e).2.2) := by
  simp only [pad]
  rw [get,Encodable.encodek,Option.getD_some]

private theorem pad_row (e i : ℕ) : row (pad e) (i+2) = raiseRow (row e i) := by
  simp only [row,pad_get,List.getD_cons_succ,List.length_cons,List.length_map]
  rw [show i+2 - ((get e).1.length + 1 + 1) = i - (get e).1.length by omega]
  have hd (n : ℕ) : raiseRow (n,[],[]) = (n,[],[]) := rfl
  rw [← hd, List.getD_map, hd]

def padded (v : ℕ → Pt → ℝ) : ℕ → Pt → ℝ
  | 0 => fun z => z 0
  | 1 => fun z => z 1
  | i+2 => v i

variable {e : ℕ} {v : ℕ → Pt → ℝ} {F : Pt → Pt}

theorem padded_value (z : Pt) (p : Poly) :
    value (fun j => padded v j z) (upTwo p) = value (fun j => v j z) p := by
  simp only [value,upTwo,List.map_map,Function.comp_def]
  have he (w : Word) : word (fun j => padded v j z) (w.map (· + 2)) =
      word (fun j => v j z) w := by simp [word,List.map_map,Function.comp_def,padded]
  simp only [he]

theorem System.pad (h : System e v) : System (Chain.pad e) (padded v) := by
  constructor
  · intro i
    match i with
    | 0 => exact (AlgebraicSeries.proj 0).analyticAt _
    | 1 => exact (AlgebraicSeries.proj 1).analyticAt _
    | i+2 => exact h.analytic i
  · have ho : read zeroName = 0 := by
      simpa [zeroName,Isolates.Level.read] using (algebraicNames.rat 0).choose_spec
    intro i
    match i with
    | 0 => simp [initial,row,pad_get,first,padded,ho]
    | 1 => simp [initial,row,pad_get,second,padded,ho]
    | i+2 => rw [padded,h.init,initial,initial,pad_row]; rfl
  · intro i
    match i with
    | 0 =>
      apply Eventually.of_forall
      intro z w
      rw [padded,(hasFDerivAt_apply (𝕜 := ℝ) 0 z).fderiv]
      simp [row,pad_get,first,Chain.word,value]
    | 1 =>
      apply Eventually.of_forall
      intro z w
      rw [padded,(hasFDerivAt_apply (𝕜 := ℝ) 1 z).fderiv]
      simp [row,pad_get,second,Chain.word,value]
    | i+2 =>
      filter_upwards [h.equation i] with z hz w
      rw [padded,hz,pad_row]
      simp only [raiseRow,padded_value]

theorem padded_field (he : ∀ᶠ z in 𝓝 (0:Pt), ∀ k, F z k = value (fun i => v i z) (field e k)) :
    ∀ᶠ z in 𝓝 (0:Pt), ∀ k, F z k = value (fun i => padded v i z) (field (pad e) k) := by
  filter_upwards [he] with z hz k
  rw [hz,show field (pad e) k = upTwo (field e k) by fin_cases k <;> simp [field,pad_get],
    padded_value]

end Plane.Chain
