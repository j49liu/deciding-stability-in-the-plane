import Plane.TaylorTipMarker

/-! # The order of the common graph factor and the two axis flags -/
noncomputable section
namespace Plane.Foliate.TaylorTip
open Euler Euler.Net Filter Topology AlgebraicSeries
open Resolve (Expansion Jet GermMap)
open BlowupJet (machine first)
open Jump (Semi)

def Breaks (g : ℕ) (s : Bool) :=
  ∃ l, Entry g (first s) (idx s l).1 (idx s l).2

def Flag (g : ℕ) (s v : Bool) :=
  if v then ¬ Breaks g s else Breaks g s

def Precisely (e h : ℕ) (i : Fin 2) (m k : ℕ) :=
  0 < k ∧ ¬ Failure e h i m k ∧ Failure e h i m (k+1)

section
variable {α : Type} [Primcodable α] {g e h m k : α → ℕ} {i : α → Fin 2}

theorem breaks_re (hg : Primrec g) (s : Bool) : REPred (fun z => Breaks (g z) s) := by
  apply enum_exists
  cases s
  · exact entry_re (hg.comp .fst) (.const 0) (.const 0) .snd
  exact entry_re (hg.comp .fst) (.const 1) .snd (.const 0)

theorem flag_semi (hg : Primrec g) (s v : Bool) :
    Semi (fun z => Flag (g z) s v) := by
  cases v
  · exact Semi.of_re (breaks_re hg s)
  exact Semi.of_not_re (breaks_re hg s)

theorem precisely_semi (he : Primrec e) (hh : Primrec h) (hi : Primrec i)
    (hm : Primrec m) (hk : Primrec k) :
    Semi (fun p => Precisely (e p) (h p) (i p) (m p) (k p)) :=
  (Semi.of_re (Primrec.nat_lt.comp (.const 0) hk).computablePred.to_re).both
    ((Semi.of_not_re (failure_re he hh hi hm hk)).both
      (Semi.of_re (failure_re he hh hi hm (Primrec.succ.comp hk))))
end

variable {e h m g : ℕ} {A B C : Jet} {F H : GermMap} {i : Fin 2} {ψ : ℝ → ℝ}

theorem flag_iff (hc : Coefficients machine g C) (s v : Bool) :
    Flag g s v ↔ (v = true ↔ Inv C s) := by
  have hn : ¬ Breaks g s ↔ Inv C s := by
    simp only [Breaks,Inv,not_exists,entry_iff hc,not_ne_iff]
  cases v <;> simp [Flag,← hn]

theorem precisely_iff (he : Coefficients machine e A) (hf : Expansion A F)
    (hh : Coefficients machine h B) (hb : Expansion B H)
    (hi : B (0,m) i ≠ 0) (hψ : Resolve.Mark B H m ψ) (k : ℕ) :
    Precisely e h i m k ↔ Route.Exact F ψ k := by
  have hs : TaylorShear.Solves H i m ψ := hψ.vanish i _ (by have := hψ.pos; omega)
  have hv := failure_iff he hf hh hb hψ.pos hi hψ.analytic hψ.zero hs
  rw [Precisely,Route.Exact,← hv k,← hv (k+1),not_not]

end Plane.Foliate.TaylorTip
