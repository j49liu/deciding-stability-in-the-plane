import Plane.ArmTest
import Plane.BranchQueryRE

/-! # A query and its marked graph share the same witness -/

noncomputable section
namespace Plane.Chain
open Euler Euler.Net Filter Topology Branch

/-- A candidate graph must pass the original multiplicity test.
The query is evaluated on that very graph before the witness is hidden. -/
def MarkQuery (e m : ℕ) (Q : Query) (answer : Bool) : Prop :=
  ∃ a j : ℕ,
    (MarkCheck e ((dy e)^[j] (field e 0)) a m ∧
      QueryTest e ((dy e)^[j] (field e 0)) a Q answer) ∨
    (MarkCheck e ((dy e)^[j] (field e 1)) a m ∧
      QueryTest e ((dy e)^[j] (field e 1)) a Q answer)

private theorem checked_re {α : Type} [Primcodable α] {e a m : α → ℕ}
    {A : α → Poly} {Q : α → Query} (he : Primrec e) (hA : Primrec A)
    (ha : Primrec a) (hm : Primrec m) (hQ : Primrec Q) (b : Bool) :
    REPred (fun z => MarkCheck (e z) (A z) (a z) (m z) ∧
      QueryTest (e z) (A z) (a z) (Q z) b) := by
  refine both ?_ (queryTest_re he hA ha hQ b)
  refine both (rows_re he hA ha) (both (transverse_re he hA ha) ?_)
  apply enum_all hm
  have hh (k : Fin 2) := accept_re (he.comp (Primrec.fst (β := ℕ))) (hA.comp .fst)
    (field_dy_pr (he.comp .fst) .snd k) (ha.comp .fst) (tangent_pr (he.comp .fst) (hA.comp .fst))
  exact both (hh 0) (hh 1)

theorem markQuery_re (b : Bool) :
    REPred (fun z : ℕ × ℕ × Query => MarkQuery z.1 z.2.1 z.2.2 b) := by
  unfold MarkQuery
  apply enum_exists
  apply enum_exists
  have hz := Primrec.fst.comp (Primrec.fst (α := (ℕ × ℕ × Query) × ℕ) (β := ℕ))
  have he := Primrec.fst.comp hz
  have hp := Primrec.snd.comp hz
  have hh (k : Fin 2) := checked_re he (field_dy_pr he .snd k) (Primrec.snd.comp .fst)
    (Primrec.fst.comp hp) (Primrec.snd.comp hp) b
  exact either (hh 0) (hh 1)

variable {e m a : ℕ} {Q : Query} {v : ℕ → Pt → ℝ} {N : Pt → Pt}

private theorem mark_iff {A : Poly} {P : Pt → ℝ} {ψ : ℝ → ℝ}
    (h : Chart e A a v P ψ)
    (he : ∀ᶠ z in 𝓝 (0:Pt), ∀ k, N z k = value (fun i => v i z) (field e k)) (m : ℕ) :
    MarkCheck e A a m ↔ ∀ k j, j < m → ∀ᶠ x in 𝓝 (0:ℝ), Resolve.along N k j ψ x = 0 := by
  have hh (k : Fin 2) (j : ℕ) :
      Accept e A ((dy e)^[j] (field e k)) a (tangent e A) ↔
        ∀ᶠ x in 𝓝 (0:ℝ), Resolve.along N k j ψ x = 0 := by
    rw [h.accept, jet_zero (restrict_analytic h.system h.curve h.origin _)]
    have ht := (graph_tends h).eventually (h.system.field_dy he j k)
    constructor
    · intro hv
      filter_upwards [ht,hv] with x hx hx' using hx.trans hx'
    intro hv
    filter_upwards [ht,hv] with x hx hx' using hx.symm.trans hx'
  constructor
  · rintro ⟨_,_,hv⟩ k j hj
    apply (hh k j).mp
    fin_cases k
    · exact (hv j hj).1
    exact (hv j hj).2
  intro hv
  have hz : P 0 = 0 := by rw [← graph_origin h]; exact h.solves.self_of_nhds
  exact ⟨(h.system.rows_iff _ a).mpr ⟨P,h.analytic,h.factor⟩,
    (transverse_iff h.system h.analytic h.factor).mpr ⟨hz,h.transverse⟩,
    fun j hj => ⟨(hh 0 j).mpr (hv 0 j hj), (hh 1 j).mpr (hv 1 j hj)⟩⟩

theorem markQuery_iff (h : System e v)
    (he : ∀ᶠ z in 𝓝 (0:Pt), ∀ k, N z k = value (fun i => v i z) (field e k)) (b : Bool) :
    MarkQuery e m Q b ↔ ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧
      (∀ k j, j < m → ∀ᶠ x in 𝓝 (0:ℝ), Resolve.along N k j ψ x = 0) ∧
      (∃ (a j : ℕ) (k : Fin 2) (P : Pt → ℝ), AnalyticAt ℝ P 0 ∧
        (∀ᶠ z in 𝓝 (0:Pt), iteratedDeriv j (fun y => N ![z 0,y] k) (z 1) = z 0 ^ a * P z) ∧
        deriv (fun y => P ![0,y]) 0 ≠ 0 ∧ ∀ᶠ x in 𝓝 (0:ℝ), P ![x,ψ x] = 0) ∧
      (b = true ↔ ∃ᶠ t in 𝓝[≠] (0:ℝ), Holds (fun i => v i ![t,ψ t]) Q) := by
  constructor
  · rintro ⟨a,j,hh⟩
    obtain ⟨k,hk,hq⟩ : ∃ k : Fin 2, MarkCheck e ((dy e)^[j] (field e k)) a m ∧
        QueryTest e ((dy e)^[j] (field e k)) a Q b :=
      hh.elim (fun hi => ⟨0,hi⟩) (fun hi => ⟨1,hi⟩)
    obtain ⟨P,hP,hf⟩ := (h.rows_iff _ a).mp hk.1
    obtain ⟨ψ,hc⟩ := hk.2.1.chart h hP hf
    refine ⟨ψ,hc.curve,hc.origin,(mark_iff hc he m).mp hk,
      ⟨a,j,k,P,hP,?_,hc.transverse,hc.solves⟩,(hc.query Q b).mp hq⟩
    filter_upwards [h.field_dy he j k,hf] with z hz hw using hz.trans hw
  rintro ⟨ψ,ha,h₀,hg,⟨a,j,k,P,hP,hf,hd,hs⟩,hq⟩
  have heq : ∀ᶠ z in 𝓝 (0:Pt), eval v ((dy e)^[j] (field e k)) z = z 0 ^ a * P z := by
    filter_upwards [h.field_dy he j k,hf] with z hz hw using hz.symm.trans hw
  have hc : Chart e ((dy e)^[j] (field e k)) a v P ψ := ⟨h,hP,heq,hd,ha,h₀,hs⟩
  have hh := And.intro ((mark_iff hc he m).mpr hg) ((hc.query Q b).mpr hq)
  refine ⟨a,j,?_⟩
  fin_cases k
  · exact Or.inl hh
  exact Or.inr hh

end Plane.Chain
