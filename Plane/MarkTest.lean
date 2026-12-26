import Plane.MarkTraverse
import Plane.MarkJet
import Plane.MarkRows
import Plane.MarkFactor
import Plane.BranchIdentity

/-! # Recognizing a curve of common zeros at the end of a finite path -/
noncomputable section
namespace Plane.Chain
open Euler Euler.Net Filter Topology Branch

def TipCheck (e : ℕ) (A : Poly) (a : ℕ) :=
  Rows e A a ∧ Transverse e A a ∧
  Accept e A (field e 0) a (tangent e A) ∧
  Accept e A (field e 1) a (tangent e A)

def Tip (e : ℕ) :=
  ∃ a j, TipCheck e ((dy e)^[j] (field e 0)) a ∨ TipCheck e ((dy e)^[j] (field e 1)) a

theorem tipCheck_re {α : Type} [Primcodable α] {e a : α → ℕ} {A : α → Poly}
    (he : Primrec e) (hA : Primrec A) (ha : Primrec a) :
    REPred (fun z => TipCheck (e z) (A z) (a z)) :=
  both (rows_re he hA ha) (both (transverse_re he hA ha)
    (both (accept_re he hA (field_pr he 0) ha (tangent_pr he hA))
      (accept_re he hA (field_pr he 1) ha (tangent_pr he hA))))

theorem tip_re : REPred Tip := by
  unfold Tip
  apply enum_exists
  apply enum_exists
  apply either
  · exact tipCheck_re (Primrec.fst.comp .fst) (field_dy_pr (Primrec.fst.comp .fst) .snd 0) (Primrec.snd.comp .fst)
  · exact tipCheck_re (Primrec.fst.comp .fst) (field_dy_pr (Primrec.fst.comp .fst) .snd 1) (Primrec.snd.comp .fst)

variable {e a : ℕ} {v : ℕ → Pt → ℝ} {F : Pt → Pt} {A : Poly}
  {P : Pt → ℝ} {ψ : ℝ → ℝ}

private theorem common (h : Chart e A a v P ψ)
    (he : ∀ᶠ z in 𝓝 (0:Pt), ∀ k, F z k = value (fun i => v i z) (field e k)) :
    (Accept e A (field e 0) a (tangent e A) ∧ Accept e A (field e 1) a (tangent e A)) ↔
      ∀ᶠ x in 𝓝 (0:ℝ), F ![x,ψ x] = 0 := by
  have hh (k : Fin 2) := (h.accept (field e k)).trans
    (jet_zero (restrict_analytic h.system h.curve h.origin (field e k)))
  rw [hh 0,hh 1]
  have ht := (graph_tends h).eventually he
  constructor
  · rintro ⟨h₀,h₁⟩
    filter_upwards [ht,h₀,h₁] with x hx h0 h1
    funext k
    exact (hx k).trans (by fin_cases k; exact h0; exact h1)
  intro hz
  rw [← eventually_and]
  filter_upwards [ht,hz] with x hx h0
  exact ⟨(hx 0).symm.trans (congrFun h0 0),(hx 1).symm.trans (congrFun h0 1)⟩

theorem Represents.tip (h : Represents e F) : Tip e ↔ Resolve.HasTip F := by
  obtain ⟨v,h,he⟩ := h
  constructor
  · rintro ⟨a,j,hh⟩
    obtain ⟨k,hr,ht,hb⟩ : ∃ k, TipCheck e ((dy e)^[j] (field e k)) a :=
      hh.elim (fun hi => ⟨0,hi⟩) (fun hi => ⟨1,hi⟩)
    obtain ⟨P,hP,hf⟩ := (h.rows_iff _ a).mp hr
    obtain ⟨ψ,hc⟩ := ht.chart h hP hf
    refine ⟨a,j,k,P,ψ,hP,?_,hc.transverse,hc.curve,hc.origin,hc.solves,(common hc he).mp hb⟩
    filter_upwards [h.field_dy he j k,hf] with z hz hw using hz.trans hw
  rintro ⟨a,j,k,P,ψ,hP,hf,hd,ha,h₀,hs,hg⟩
  have heq : ∀ᶠ z in 𝓝 (0:Pt), eval v ((dy e)^[j] (field e k)) z = z 0 ^ a * P z := by
    filter_upwards [h.field_dy he j k,hf] with z hz hw using hz.symm.trans hw
  have hc : Chart e ((dy e)^[j] (field e k)) a v P ψ := ⟨h,hP,heq,hd,ha,h₀,hs⟩
  have hz : P 0 = 0 := by rw [← graph_origin hc]; exact hs.self_of_nhds
  have hh : TipCheck e ((dy e)^[j] (field e k)) a :=
    ⟨(h.rows_iff _ a).mpr ⟨P,hP,heq⟩,(transverse_iff h hP heq).mpr ⟨hz,hd⟩,
      (common hc he).mpr hg⟩
  exact ⟨a,j,by fin_cases k; exact Or.inl hh; exact Or.inr hh⟩

end Plane.Chain
