import Plane.ResolveSlope
import Plane.BlowupRoots

/-! # Enumerating finite covers of the bad directions -/
noncomputable section
namespace Plane.Resolve
open Euler Euler.Net AlgebraicSeries BlowupJet Focal.Exact BlowupRoots

abbrev Candidates := List (ℕ × ℕ)

def Cover (m T : ℕ) (s : Bool) (L : Candidates) :=
  ∃ b : ℕ, test m (fun x => (slopePoly (read T) m s 0).eval x) (algebraicNames.val b) L ∨
    test m (fun x => (slopePoly (read T) m s 1).eval x) (algebraicNames.val b) L

variable {α : Type} [Primcodable α] {m t b : α → ℕ} {w : α → Candidates}

theorem grid_re (hm : Primrec m) (ht : Primrec t) (hb : Primrec b) (hw : Primrec w)
    (s : Bool) (k : Fin 2) :
    REPred (fun i => test (m i) (fun x => (slopePoly (read (t i)) (m i) s k).eval x)
      (algebraicNames.val (b i)) (w i)) := by
  apply both (Primrec.nat_le.comp (Primrec.list_length.comp hw) hm).computablePred.to_re
  apply both ((Known.code _ hb).ne_re (Known.zero _))
  apply enum_all (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) hm))
  apply ((slope_known (ht.comp .fst) (hm.comp .fst) .snd s k).pow (.const 2)).eq_re
  apply ((Known.code _ (hb.comp .fst)).pow (.const 2)).mul
  apply Known.listProd (0,0) (hw.comp .fst)
  exact (((Known.nat _ (Primrec.snd.comp .fst)).sub
    (Known.code _ (Primrec.fst.comp .snd))).pow (.const 2)).add
      ((Known.code _ (Primrec.snd.comp .snd)).pow (.const 2))

theorem cover_re (hm : Primrec m) (ht : Primrec t) (hw : Primrec w) (s : Bool) :
    REPred (fun i => Cover (m i) (t i) s (w i)) := by
  apply enum_exists
  exact either (grid_re (hm.comp .fst) (ht.comp .fst) .snd (hw.comp .fst) s 0)
    (grid_re (hm.comp .fst) (ht.comp .fst) .snd (hw.comp .fst) s 1)

section
variable {A : Jet} {e m T : ℕ} {s : Bool} {L : Candidates} {c : ℝ}

theorem Cover.mem (h : Cover m T s L) (he : Coefficients machine e A)
    (ht : Isolates.Valid machine e m T) (hz : child A m s c (0,0) = 0) :
    ∃ r ∈ L, c = algebraicNames.val r.1 := by
  obtain ⟨b,hb⟩ := h
  have hr (k : Fin 2) (hk : test m (fun x => (slopePoly (read T) m s k).eval x)
      (algebraicNames.val b) L) : ∃ r ∈ L, c = algebraicNames.val r.1 := by
    rw [slope_read he ht] at hk
    have hu : (slopePoly A m s k).eval c = 0 := by rw [slope_eval,hz]; rfl
    obtain ⟨r,hr,hc,_⟩ := (hk.roots (slope_degree A m s k) c).mp hu
    exact ⟨r,hr,hc⟩
  exact hb.elim (hr 0) (hr 1)

theorem program_step (h : Coefficients machine e A) (ho : Order A m) (s : Bool) (c : ℕ) :
    Coefficients machine (BlowupJet.next e (false,s,c))
      (child A m s (algebraicNames.val c)) :=
  next_coeff h (p := (false,s,c)) (ho.leading s _)

theorem program_order (h : Coefficients machine e A) :
    OrderAt e (false,false,0) m ↔ Order A m := by
  rw [orderAt_iff h]
  refine ⟨fun hl => ?_,fun ho => ho.leading _ _⟩
  have hn : A ≠ 0 := by
    obtain ⟨j,hj⟩ := hl.2
    rintro rfl
    exact hj (by simp [stepRaw,raw,pull])
  obtain ⟨n,ho⟩ := order_exists hn
  exact hl.unique (ho.leading false (algebraicNames.val 0)) ▸ ho

end
end Plane.Resolve
