import Plane.MarkPart

/-! # Vertical derivatives of the represented field -/
noncomputable section
namespace Plane.Chain
open Euler.Net Filter Topology

theorem System.field_dy {e : ℕ} {v : ℕ → Pt → ℝ} {F : Pt → Pt} (h : System e v)
    (he : ∀ᶠ z in 𝓝 (0:Pt), ∀ k, F z k = value (fun i => v i z) (field e k))
    (j : ℕ) (k : Fin 2) :
    ∀ᶠ z in 𝓝 (0:Pt), iteratedDeriv j (fun y => F ![z 0,y] k) (z 1) =
      eval v ((Chain.dy e)^[j] (field e k)) z := by
  filter_upwards [he.eventually_nhds, h.dy (field e k) j] with z hz hd
  have ht : Tendsto (fun y : ℝ => (![z 0,y] : Pt)) (𝓝 (z 1)) (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact tendsto_const_nhds
    · exact tendsto_id
  have hh : (fun y => F ![z 0,y] k) =ᶠ[𝓝 (z 1)] (fun y => eval v (field e k) ![z 0,y]) :=
    (ht.eventually hz).mono fun _ hy => hy k
  exact (hh.iteratedDeriv_eq j).trans hd.symm

theorem field_dy_pr {α : Type} [Primcodable α] {e j : α → ℕ}
    (he : Primrec e) (hj : Primrec j) (k : Fin 2) :
    Primrec (fun z => (dy (e z))^[j z] (field (e z) k)) :=
  Primrec.nat_iterate (h := fun z => dy (e z)) hj (field_pr he k)
    (dy_pr (he.comp .fst) .snd).to₂

end Plane.Chain
