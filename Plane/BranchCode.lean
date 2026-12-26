import Plane.ChainCompiler
import Plane.ChainLocal

/-!
# Taylor data for an implicit equation after exceptional division

The first coordinate is an arbitrary polynomial expression in the
chain. The second coordinate is the residual equation P after division
of the expression A by a known power of x.
-/
noncomputable section
namespace Plane.Branch
open Chain Euler.Net AlgebraicSeries Filter Topology
open Resolve (Expansion Jet)

def path (ψ : ℝ → ℝ) (t : ℝ) : Pt := ![t,ψ t]

structure Chart (e : ℕ) (A : Poly) (a : ℕ) (v : ℕ → Pt → ℝ)
    (P : Pt → ℝ) (ψ : ℝ → ℝ) : Prop where
  system : Chain.System e v
  analytic : AnalyticAt ℝ P 0
  factor : ∀ᶠ z in 𝓝 (0:Pt), Chain.eval v A z = z 0 ^ a * P z
  transverse : deriv (fun y => P ![0,y]) 0 ≠ 0
  curve : AnalyticAt ℝ ψ 0
  origin : ψ 0 = 0
  solves : ∀ᶠ t in 𝓝 (0:ℝ), P (path ψ t) = 0

def pair (v : ℕ → Pt → ℝ) (B : Poly) (P : Pt → ℝ) (z : Pt) : Pt :=
  ![Chain.eval v B z,P z]

def delay (a : ℕ) (J : Jet) (r : Index) : Pt :=
  ![J r 0,if a ≤ r.1 then J (r.1-a,r.2) 1 else 0]

def repack (e : ℕ) (A B : Poly) := Encodable.encode ((get e).1,B,A)

def encode (e : ℕ) (A B : Poly) (a : ℕ) := Nat.pair (repack e A B) a

def graph : Isolates.Graph := fun l i j c =>
  ∃ x y, Chain.graph l.unpair.1 i j x ∧ Chain.graph l.unpair.1 (i+l.unpair.2) j y ∧
    c = (x.1,y.2)

variable {e a : ℕ} {A B : Poly} {v : ℕ → Pt → ℝ} {P : Pt → ℝ} {ψ : ℝ → ℝ}

theorem delay_sum {J : Jet} {z y : Pt} (h : HasSum (term J z) y) (a : ℕ) :
    HasSum (term (delay a J) z) ![y 0,z 0 ^ a * y 1] := by
  have he (k : Fin 2) : HasSum (fun i => term (delay a J) z i k) (![y 0,z 0^a*y 1] k) := by
    fin_cases k
    · exact (proj 0).hasSum h
    let shift := fun r : Index => (r.1+a,r.2)
    have hi : Function.Injective shift := by
      rintro ⟨i,j⟩ ⟨m,n⟩ hmn
      simpa [shift] using hmn
    have hn : ∀ r ∉ Set.range shift, term (delay a J) z r 1 = 0 := by
      rintro ⟨i,j⟩ hu
      have hu' : ¬a ≤ i := fun hi => hu ⟨(i-a,j),by simp [shift,Nat.sub_add_cancel hi]⟩
      simp [term,delay,hu']
    apply (hi.hasSum_iff hn).mp
    apply (((proj 1).hasSum h).mul_left (z 0 ^ a)).congr_fun
    intro r
    simp [Function.comp,term,delay,shift,pow_add,proj]
    ring
  apply tendsto_pi_nhds.mpr
  intro k
  simpa only [HasSum,Finset.sum_apply,Function.comp_def] using he k


@[simp] theorem repack_get (e : ℕ) (A B : Poly) :
    get (repack e A B) = ((get e).1,B,A) := by simp [Chain.get,repack]

theorem Chart.repack_system (h : Chart e A a v P ψ) (B : Poly) :
    Chain.System (repack e A B) v := by
  refine ⟨h.system.analytic,fun i => ?_,fun i => ?_⟩
  · simp only [initial,row,repack_get]
    exact h.system.init i
  · simp only [row,repack_get]
    exact h.system.equation i

private theorem stitch (a : ℕ) (J : Jet) (i j : ℕ) (x y : Isolates.Coeff)
    (hx : vector x = delay a J (i,j)) (hy : vector y = delay a J (i+a,j)) :
    vector (x.1,y.2) = J (i,j) := by
  have h₁ := congrFun hx 0
  have h₂ := congrFun hy 1
  simp only [vector,delay,Matrix.cons_val_zero,Matrix.cons_val_one,Nat.le_add_left,
    ite_true,Nat.add_sub_cancel] at h₁ h₂
  funext k
  fin_cases k
  · exact h₁
  · exact h₂

private theorem delay_coeff_aux (a : ℕ) (J : Jet)
    (g : ℕ → ℕ → Isolates.Coeff → Prop) (l : ℕ) (G : Isolates.Graph)
    (he : ∀ i j c, G l i j c ↔ ∃ x y, g i j x ∧ g (i+a) j y ∧ c = (x.1,y.2))
    (ht : ∀ i j, ∃ c, g i j c)
    (hc : ∀ i j x, g i j x → vector x = delay a J (i,j)) :
    Coefficients G l J := by
  constructor
  · intro i j
    obtain ⟨x,hx⟩ := ht i j
    obtain ⟨y,hy⟩ := ht (i+a) j
    exact ⟨(x.1,y.2),(he _ _ _).mpr ⟨x,y,hx,hy,rfl⟩⟩
  intro i j c hu
  obtain ⟨x,y,hx,hy,rfl⟩ := (he _ _ _).mp hu
  exact stitch a J i j x y (hc _ _ _ hx) (hc _ _ _ hy)

theorem delay_coeff {s : ℕ} {J : Jet} (hc : Coefficients Chain.graph s (delay a J)) :
    Coefficients graph (Nat.pair s a) J :=
  delay_coeff_aux a J (Chain.graph s) (Nat.pair s a) graph
    (fun i j c => by simp only [graph,Nat.unpair_pair]) hc.get hc.exactCoeff

theorem Chart.coefficients (h : Chart e A a v P ψ) (B : Poly) {J : Jet}
    (hj : Expansion J (pair v B P)) :
    Coefficients graph (encode e A B a) J := by
  let F := pair v B (Chain.eval v A)
  have hv : Represents (repack e A B) F := by
    refine ⟨_,h.repack_system B,Eventually.of_forall fun z k => ?_⟩
    fin_cases k <;> simp [field,F,pair,Chain.eval] <;> rfl
  have ht : Expansion (delay a J) F := by
    filter_upwards [hj,h.factor] with z hz he
    simpa only [F,pair,he,Matrix.cons_val_zero,Matrix.cons_val_one] using delay_sum hz a
  have hs := hv.samples ht
  exact delay_coeff (hs.coefficients hs.algebraic)

theorem Chart.data (h : Chart e A a v P ψ) (B : Poly) :
    ∃ J, Coefficients graph (encode e A B a) J ∧ Expansion J (pair v B P) ∧
      J (0,1) 1 ≠ 0 := by
  have hf : AnalyticAt ℝ (pair v B P) 0 := by
    apply AnalyticAt.pi
    intro i
    fin_cases i
    · exact h.system.poly B
    · exact h.analytic
  obtain ⟨J,hJ⟩ := BlowupLift.Taylor.of_analytic hf
  refine ⟨J,h.coefficients B hJ,hJ,?_⟩
  have hv := hJ.axis_deriv 1 1
  have hh : deriv (fun y => P ![0,y]) 0 = J (0,1) 1 := by
    simpa [iteratedDeriv_one,pair] using hv
  exact hh ▸ h.transverse

end Plane.Branch
