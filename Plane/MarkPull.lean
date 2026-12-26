import Plane.ChainLocal
import Plane.ChainIdealBasis
import Plane.ChainIdealREWitness
import Plane.BlowupJetDiff
import Plane.ResolveCompact

/-!
# Pulling a finite chain back through a centered blow-up chart

The new first two generators are the input coordinates. Shifting each
old letter by two preserves every algebraic constant in the tail of the
table. The row transformation uses the two columns of the chart Jacobian.
-/
noncomputable section
namespace Plane.Chain
open Euler.Net Filter Topology
open Isolates.Level (read)
open BlowupJet (chart jac chart_deriv)
open Focal.Exact (algebraicNames)

private def originName := (algebraicNames.rat 0).choose

private def xRow : Row := (originName,[[]],[])
private def yRow : Row := (originName,[],[[]])

def upTwo (p : Poly) : Poly := p.map fun w => w.map (· + 2)

private def pullRow (s : Bool) (m : ℕ) (r : Row) : Row :=
  let u := upTwo (bif s then r.2.2 else r.2.1)
  let v := upTwo (bif s then r.2.1 else r.2.2)
  (r.1, u ++ times v [[1],[m+2]], times v [[0]])

def pull (e : ℕ) (s : Bool) (c : ℕ) : ℕ :=
  let t := get e
  let rows := xRow :: yRow :: t.1.map (pullRow s (c + t.1.length))
  Encodable.encode (rows,upTwo t.2.1,upTwo t.2.2)

theorem upTwo_pr : Primrec upTwo := by
  have hw : Primrec (fun w : Word => w.map (· + 2)) :=
    Primrec.list_map (g := fun _ i => i + 2) .id
      (Primrec.nat_add.comp .snd (.const 2)).to₂
  exact Primrec.list_map (g := fun _ (w : Word) => w.map (· + 2)) .id (hw.comp .snd).to₂

private theorem pullRow_pr {α : Type} [Primcodable α] {s : α → Bool} {m : α → ℕ}
    {r : α → Row} (hs : Primrec s) (hm : Primrec m) (hr : Primrec r) :
    Primrec (fun z => pullRow (s z) (m z) (r z)) := by
  have hx := Primrec.fst.comp (Primrec.snd.comp hr)
  have hy := Primrec.snd.comp (Primrec.snd.comp hr)
  have hu := upTwo_pr.comp (Primrec.cond hs hy hx)
  have hv := upTwo_pr.comp (Primrec.cond hs hx hy)
  have ha : Primrec (fun z => [[1],[m z+2]] : α → Poly) :=
    Primrec.list_cons.comp (.const [1]) (Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.nat_add.comp hm (.const 2)) (.const [])) (.const []))
  exact (Primrec.fst.comp hr).pair
    ((Primrec.list_append.comp hu (times_pr.comp hv ha)).pair (times_pr.comp hv (.const [[0]])))

theorem pull_pr {α : Type} [Primcodable α] {e c : α → ℕ} {s : α → Bool}
    (he : Primrec e) (hs : Primrec s) (hc : Primrec c) :
    Primrec (fun z => pull (e z) (s z) (c z)) := by
  have ht := get_pr.comp he
  have hl := Primrec.fst.comp ht
  have hm := Primrec.nat_add.comp hc (Primrec.list_length.comp hl)
  have hr := Primrec.list_map (g := fun z => pullRow (s z) (c z + (get (e z)).1.length))
    hl (pullRow_pr (hs.comp .fst) (hm.comp .fst) .snd).to₂
  have hy := Primrec.list_cons.comp (.const xRow) (Primrec.list_cons.comp (.const yRow) hr)
  exact Primrec.encode.comp (hy.pair
    ((upTwo_pr.comp (Primrec.fst.comp (Primrec.snd.comp ht))).pair
      (upTwo_pr.comp (Primrec.snd.comp (Primrec.snd.comp ht)))))

variable {e c : ℕ} {v : ℕ → Pt → ℝ}

private theorem pull_get (e : ℕ) (s : Bool) (c : ℕ) :
    get (pull e s c) =
      (xRow :: yRow :: (get e).1.map (pullRow s (c + (get e).1.length)),
        upTwo (get e).2.1,upTwo (get e).2.2) := by
  simp only [pull]
  rw [get,Encodable.encodek,Option.getD_some]

theorem pull_field (e : ℕ) (s : Bool) (c : ℕ) (k : Fin 2) :
    field (pull e s c) k = upTwo (field e k) := by
  fin_cases k <;> simp [field,pull_get]

private theorem pull_row (e : ℕ) (s : Bool) (c i : ℕ) :
    row (pull e s c) (i+2) = pullRow s (c + (get e).1.length) (row e i) := by
  simp only [row,pull_get,List.getD_cons_succ,List.length_cons,List.length_map]
  rw [show i+2 - ((get e).1.length + 1 + 1) = i - (get e).1.length by omega]
  have hd (m n : ℕ) : pullRow s m (n,[],[]) = (n,[],[]) := by cases s <;> rfl
  rw [← hd (c + (get e).1.length), List.getD_map, hd]

def pullGenerators (v : ℕ → Pt → ℝ) (s : Bool) (c : ℕ) : ℕ → Pt → ℝ
  | 0 => fun z => z 0
  | 1 => fun z => z 1
  | i+2 => v i ∘ chart s (read c)

theorem upTwo_value (s : Bool) (c : ℕ) (z : Pt) (p : Poly) :
    value (fun j => pullGenerators v s c j z) (upTwo p) =
      value (fun j => v j (chart s (read c) z)) p := by
  simp only [value,upTwo,List.map_map,Function.comp_def]
  have he (w : Word) : word (fun j => pullGenerators v s c j z) (w.map (· + 2)) =
      word (fun j => v j (chart s (read c) z)) w := by
    simp [word,List.map_map,Function.comp_def,pullGenerators]
  simp only [he]


private theorem constant_letter (h : System e v) (c : ℕ) :
    ∀ᶠ z in 𝓝 (0:Pt), v (c + (get e).1.length) z = read c := by
  have hi : ¬ c + (get e).1.length < (get e).1.length :=
    not_lt.mpr (Nat.le_add_left _ _)
  filter_upwards [h.env_letter (c + (get e).1.length)] with z hz
  simpa [env,hi,initial,row] using hz.symm

private theorem chart_at_zero (s : Bool) (c : ℝ) : chart s c 0 = 0 := by
  ext i
  cases s <;> fin_cases i <;> simp [chart]

private theorem pull_analytic (h : System e v) (s : Bool) (c i : ℕ) :
    AnalyticAt ℝ (pullGenerators v s c i) 0 := by
  match i with
  | 0 => exact (AlgebraicSeries.proj 0).analyticAt _
  | 1 => exact (AlgebraicSeries.proj 1).analyticAt _
  | i+2 =>
    have hC : AnalyticAt ℝ (chart s (read c)) 0 := by
      apply AnalyticAt.pi
      intro k
      have h₀ := (AlgebraicSeries.proj 0).analyticAt (0:Pt)
      have h₁ := (AlgebraicSeries.proj 1).analyticAt (0:Pt)
      have hv := h₀.fun_mul (h₁.fun_add (analyticAt_const (v := read c)))
      cases s <;> fin_cases k <;> first | exact h₀ | exact hv
    exact (h.analytic i).comp_of_eq hC (chart_at_zero _ _)

private theorem pull_init (h : System e v) (s : Bool) (c i : ℕ) :
    pullGenerators v s c i 0 = initial (pull e s c) i := by
  have ho : read originName = 0 := by
    simpa [originName,Isolates.Level.read] using (algebraicNames.rat 0).choose_spec
  match i with
  | 0 => simp [initial,row,pull_get,xRow,pullGenerators,ho]
  | 1 => simp [initial,row,pull_get,yRow,pullGenerators,ho]
  | i+2 =>
    rw [pullGenerators,Function.comp_apply,chart_at_zero,h.init,initial,initial,pull_row]
    rfl

private theorem pull_equation (h : System e v) (s : Bool) (c i : ℕ) :
    ∀ᶠ z in 𝓝 (0:Pt), ∀ w : Pt,
      fderiv ℝ (pullGenerators v s c i) z w =
        w 0 * value (fun j => pullGenerators v s c j z) (row (pull e s c) i).2.1 +
        w 1 * value (fun j => pullGenerators v s c j z) (row (pull e s c) i).2.2 := by
  match i with
  | 0 =>
    apply Eventually.of_forall
    intro z w
    rw [pullGenerators,(hasFDerivAt_apply (𝕜 := ℝ) 0 z).fderiv]
    simp [row,pull_get,xRow,word,value]
  | 1 =>
    apply Eventually.of_forall
    intro z w
    rw [pullGenerators,(hasFDerivAt_apply (𝕜 := ℝ) 1 z).fderiv]
    simp [row,pull_get,yRow,word,value]
  | i+2 =>
    have ht := Resolve.chart_tendsto s (read c)
    filter_upwards [ht.eventually (constant_letter h c),ht.eventually (h.equation i),
      ht.eventually (h.analytic i).eventually_analyticAt] with z hc he ha
    intro w
    have hd := ha.differentiableAt.hasFDerivAt.comp z (chart_deriv s (read c) z)
    rw [pullGenerators,hd.fderiv,ContinuousLinearMap.comp_apply,he,pull_row]
    have hv : value (fun j => pullGenerators v s c j z)
        [[1],[c + (get e).1.length + 2]] = z 1 + read c := by
      simp [value,word,pullGenerators,hc]
    have hu : value (fun j => pullGenerators v s c j z) [[0]] = z 0 := by
      simp [value,word,pullGenerators]
    simp only [pullRow,value_append,times_value,upTwo_value,hv,hu]
    cases s <;> simp [jac,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring

theorem System.pull (h : System e v) (s : Bool) (c : ℕ) :
    System (Chain.pull e s c) (pullGenerators v s c) :=
  ⟨pull_analytic h s c,pull_init h s c,pull_equation h s c⟩

theorem Represents.pull {F : Pt → Pt} (h : Represents e F) (s : Bool) (c : ℕ) :
    Represents (Chain.pull e s c) (F ∘ chart s (read c)) := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨_,hv.pull s c,?_⟩
  filter_upwards [(Resolve.chart_tendsto s (read c)).eventually he] with z hz
  intro k
  rw [Function.comp_apply,hz,pull_field,upTwo_value]

end Plane.Chain
