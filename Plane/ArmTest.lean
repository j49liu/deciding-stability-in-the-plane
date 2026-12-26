import Plane.MarkTest

/-! # Testing common vertical vanishing along an implicit branch -/
noncomputable section
namespace Plane.Chain
open Euler Euler.Net Filter Topology Branch

def MarkCheck (e : ℕ) (A : Poly) (a m : ℕ) :=
  Rows e A a ∧ Transverse e A a ∧ ∀ l < m,
    Accept e A ((dy e)^[l] (field e 0)) a (tangent e A) ∧
    Accept e A ((dy e)^[l] (field e 1)) a (tangent e A)

def Marked (e m : ℕ) :=
  ∃ a j, MarkCheck e ((dy e)^[j] (field e 0)) a m ∨
    MarkCheck e ((dy e)^[j] (field e 1)) a m

private theorem markCheck_re {α : Type} [Primcodable α] {e a m : α → ℕ} {A : α → Poly}
    (he : Primrec e) (hA : Primrec A) (ha : Primrec a) (hm : Primrec m) :
    REPred (fun z => MarkCheck (e z) (A z) (a z) (m z)) := by
  refine both (rows_re he hA ha) (both (transverse_re he hA ha) ?_)
  apply enum_all hm
  have hh (k : Fin 2) := accept_re (he.comp (Primrec.fst (β := ℕ))) (hA.comp .fst)
    (field_dy_pr (he.comp .fst) .snd k) (ha.comp .fst) (tangent_pr (he.comp .fst) (hA.comp .fst))
  exact both (hh 0) (hh 1)

theorem marked_re : REPred (fun z : ℕ × ℕ => Marked z.1 z.2) := by
  unfold Marked
  apply enum_exists
  apply enum_exists
  have he : Primrec (fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp .fst)
  have hh (k : Fin 2) := markCheck_re he (field_dy_pr he .snd k)
    (Primrec.snd.comp .fst) (Primrec.snd.comp (Primrec.fst.comp .fst))
  exact either (hh 0) (hh 1)

variable {e a : ℕ} {v : ℕ → Pt → ℝ} {N : Pt → Pt} {A : Poly}
  {P : Pt → ℝ} {ψ : ℝ → ℝ}

private theorem common_along (h : Chart e A a v P ψ)
    (he : ∀ᶠ z in 𝓝 (0:Pt), ∀ k, N z k = value (fun i => v i z) (field e k)) (m : ℕ) :
    (∀ l < m, Accept e A ((dy e)^[l] (field e 0)) a (tangent e A) ∧
      Accept e A ((dy e)^[l] (field e 1)) a (tangent e A)) ↔
    ∀ k j, j < m → ∀ᶠ x in 𝓝 (0:ℝ), Resolve.along N k j ψ x = 0 := by
  have hh (k : Fin 2) (j : ℕ) :
      Accept e A ((dy e)^[j] (field e k)) a (tangent e A) ↔
        ∀ᶠ x in 𝓝 (0:ℝ), Resolve.along N k j ψ x = 0 := by
    rw [h.accept, jet_zero (restrict_analytic h.system h.curve h.origin _)]
    have ht := (graph_tends h).eventually (h.system.field_dy he j k)
    constructor
    · intro hv
      filter_upwards [ht,hv] with x hx hx' using hx.trans hx'
    · intro hv
      filter_upwards [ht,hv] with x hx hx' using hx.symm.trans hx'
  constructor
  · intro hv k j hj
    apply (hh k j).mp
    fin_cases k
    · exact (hv j hj).1
    · exact (hv j hj).2
  exact fun hv j hj => ⟨(hh 0 j).mpr (hv 0 j hj), (hh 1 j).mpr (hv 1 j hj)⟩

theorem Represents.marked (h : Represents e N) (m : ℕ) :
    Marked e m ↔ ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧
      (∀ k j, j < m → ∀ᶠ x in 𝓝 (0:ℝ), Resolve.along N k j ψ x = 0) ∧
      ∃ (a j : ℕ) (k : Fin 2) (P : Pt → ℝ), AnalyticAt ℝ P 0 ∧
        (∀ᶠ z in 𝓝 (0:Pt), iteratedDeriv j (fun y => N ![z 0,y] k) (z 1) = z 0 ^ a * P z) ∧
        deriv (fun y => P ![0,y]) 0 ≠ 0 ∧ ∀ᶠ x in 𝓝 (0:ℝ), P ![x,ψ x] = 0 := by
  obtain ⟨v,h,he⟩ := h
  constructor
  · rintro ⟨a,j,hh⟩
    obtain ⟨k,hr,ht,hb⟩ : ∃ k, MarkCheck e ((dy e)^[j] (field e k)) a m :=
      hh.elim (fun hi => ⟨0,hi⟩) (fun hi => ⟨1,hi⟩)
    obtain ⟨P,hP,hf⟩ := (h.rows_iff _ a).mp hr
    obtain ⟨ψ,hc⟩ := ht.chart h hP hf
    refine ⟨ψ,hc.curve,hc.origin,(common_along hc he m).mp hb,a,j,k,P,hP,?_,
      hc.transverse,hc.solves⟩
    filter_upwards [h.field_dy he j k,hf] with z hz hw using hz.trans hw
  rintro ⟨ψ,ha,h₀,hg,a,j,k,P,hP,hf,hd,hs⟩
  have heq : ∀ᶠ z in 𝓝 (0:Pt), eval v ((dy e)^[j] (field e k)) z = z 0 ^ a * P z := by
    filter_upwards [h.field_dy he j k,hf] with z hz hw using hz.symm.trans hw
  have hc : Chart e ((dy e)^[j] (field e k)) a v P ψ := ⟨h,hP,heq,hd,ha,h₀,hs⟩
  have hz : P 0 = 0 := by rw [← graph_origin hc]; exact hs.self_of_nhds
  have hh : MarkCheck e ((dy e)^[j] (field e k)) a m :=
    ⟨(h.rows_iff _ a).mpr ⟨P,hP,heq⟩,(transverse_iff h hP heq).mpr ⟨hz,hd⟩,
      (common_along hc he m).mpr hg⟩
  exact ⟨a,j,by fin_cases k; exact Or.inl hh; exact Or.inr hh⟩

end Plane.Chain
