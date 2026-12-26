import Plane.TaylorAlgDefs

/-! # Scalar coefficients and the monomial programs -/
noncomputable section
namespace Plane.Foliate.TaylorAlg
open Euler Euler.Net Filter Topology
open AlgebraicSeries (Index Coefficients term vector)
open Focal.Exact (algebraicNames Known)
open BlowupJet (machine compile compile_pr recode)
open Isolates (Coeff)
open Resolve (Jet Expansion)

def Says (c : Coeff) (v : ℝ) := c.2 = c.1 ∧ algebraicNames.val c.1 = v

theorem says_re {α : Type} [Primcodable α] {c : α → Coeff} {v : α → ℝ}
    (hc : Primrec c) (hv : algebraicNames.Known v) :
    REPred (fun a => Says (c a) (v a)) :=
  both (Primrec.eq.comp (Primrec.snd.comp hc) (Primrec.fst.comp hc)).computablePred.to_re
    ((Known.code algebraicNames (Primrec.fst.comp hc)).eq_re hv)

theorem says_exists {v : ℝ} (hv : algebraicNames.Known (fun _ : ℕ => v)) :
    ∃ c, Says c v := by
  obtain ⟨t,_,ht⟩ := hv
  exact ⟨(t 0,t 0),rfl,ht 0⟩

theorem Says.vector_eq {c : Coeff} {v : ℝ} (hc : Says c v) : vector c = fun _ => v := by
  funext i
  fin_cases i
  · exact hc.2
  exact (congrArg algebraicNames.val hc.1).trans hc.2

def scalar (a : Index → ℝ) : Jet := fun p _ => a p

def mono (p : Index) (s : ℕ) (q : Index) := if q = p then (s:ℝ) else 0

def monoGraph (p : Index) : Isolates.Graph := fun s i j c => Says c (mono p s (i,j))

theorem mono_known {α : Type} [Primcodable α] {s : α → ℕ} {q : α → Index} (p : Index)
    (hs : Primrec s) (hq : Primrec q) :
    algebraicNames.Known (fun x => mono p (s x) (q x)) :=
  Known.ite (Primrec.eq.comp hq (.const p)) (Known.nat _ hs) (Known.zero _)

theorem monoGraph_re (p : Index) : Isolates.Enumerable (monoGraph p) := by
  have ht := Primrec.snd (α := ℕ) (β := ℕ × ℕ × Coeff)
  have hr := Primrec.snd.comp ht
  exact says_re (Primrec.snd.comp hr) (mono_known p .fst
    ((Primrec.fst.comp ht).pair (Primrec.fst.comp hr)))

theorem scalar_named {e : ℕ} {a : Index → ℝ} {f : Pt → ℝ}
    (hc : Coefficients machine e (scalar a))
    (he : ∀ᶠ z in 𝓝 (0:Pt), HasSum (fun p : Index => z 0^p.1 * z 1^p.2 * a p) (f z)) :
    Named e f := by
  refine ⟨_,fun z _ => f z,hc,?_,Eventually.of_forall fun _ => rfl⟩
  filter_upwards [he] with z hz
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [HasSum,term,scalar,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hz

theorem mono_named (p : Index) (s : ℕ) :
    Named (compile (monoGraph_re p) s) (fun z => z 0^p.1 * z 1^p.2 * (s:ℝ)) := by
  apply scalar_named (a := mono p s)
  · apply (recode (monoGraph_re p)).mpr
    constructor
    · intro i j
      exact says_exists (mono_known p (.const s) (.const (i,j)))
    exact fun _ _ _ hc => Says.vector_eq hc
  filter_upwards with z
  apply (hasSum_ite_eq p _).congr_fun
  intro q
  by_cases hq : q = p <;> simp [mono,hq]

def num := compile (monoGraph_re (0,0))

theorem num_pr : Primrec num := compile_pr (monoGraph_re (0,0))

theorem named_num (s : ℕ) : Named (num s) (fun _ => (s:ℝ)) := by
  simpa [num] using mono_named (0,0) s

theorem named_coord (i : Fin 2) : ∃ e, Named e (fun z => z i) := by
  fin_cases i
  · exact ⟨_,by simpa using mono_named (1,0) 1⟩
  exact ⟨_,by simpa using mono_named (0,1) 1⟩

end Plane.Foliate.TaylorAlg
