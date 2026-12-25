import Plane.SeriesOracleExact

/-!
# A single index set of Taylor inputs

An input is the pair of indices for the coefficient and cutoff graphs.
The graphs may fail to enumerate any output on invalid indices. If an
input names a field, the coefficients and hence the field are unique.
-/

noncomputable section
namespace Plane.Euler.Net.Series
open Rates.Universal

def graph (R : ℕ → ℕ → Prop) (e i j k : ℕ) := R e (Nat.pair i (Nat.pair j k))

private theorem enumerable_graph {R : ℕ → ℕ → Prop} (he : Scalar.Enumerable R) {v : ℕ → ℕ} (h : Primrec v) :
    REPred (fun z : ℕ × ℕ × ℕ × ℕ => graph R (v z.1) z.2.1 z.2.2.1 z.2.2.2) := by
  have hp : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => Nat.pair z.2.1 (Nat.pair z.2.2.1 z.2.2.2)) :=
    Primrec₂.natPair.comp (Primrec.fst.comp .snd) (Primrec₂.natPair.comp
      (Primrec.fst.comp (Primrec.snd.comp .snd)) (Primrec.snd.comp (Primrec.snd.comp .snd)))
  have ht := pre (P := fun t : ℕ × ℕ => R t.1 t.2) he ((h.comp .fst).pair hp)
  exact ht

private def fromGraph {R : ℕ → ℕ → Prop} (hr : Scalar.Enumerable R) {f g : ℕ → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Taylor where
  coeff e := graph R (f e)
  cutoff e := graph R (g e)
  coeff_re := enumerable_graph hr hf
  cutoff_re := enumerable_graph hr hg

def decoder : Taylor := fromGraph enumerable (Primrec.fst.comp .unpair) (Primrec.snd.comp .unpair)

private theorem specialize {P : ℕ → ℕ → ℕ → ℕ → Prop}
    (hp : REPred (fun z : ℕ × ℕ × ℕ × ℕ => P z.1 z.2.1 z.2.2.1 z.2.2.2)) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e, graph U (f e) = P e := by
  have h : Scalar.Enumerable (fun e t => P e t.unpair.1 t.unpair.2.unpair.1 t.unpair.2.unpair.2) := by
    have hv : Primrec (fun z : ℕ × ℕ => z.2.unpair) := Primrec.unpair.comp .snd
    have hg := Primrec.fst.pair ((Primrec.fst.comp hv).pair
      (Primrec.unpair.comp (Primrec.snd.comp hv)))
    exact pre hp hg
  obtain ⟨f,hf,he⟩ := universal h
  refine ⟨f,hf,fun e => ?_⟩
  funext i j k
  exact propext (by simpa only [graph,Nat.unpair_pair] using (he e (Nat.pair i (Nat.pair j k))).symm)

theorem recode (p : Taylor) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e A F, ExactName p e A F → ExactName decoder (f e) A F := by
  obtain ⟨u,hu,eu⟩ := specialize (P := p.coeff) p.coeff_re
  obtain ⟨v,hv,ev⟩ := specialize (P := p.cutoff) p.cutoff_re
  refine ⟨fun e => Nat.pair (u e) (v e),Primrec₂.natPair.comp hu hv,?_⟩
  intro e A F h
  refine ⟨h.represents,?_,?_,?_,?_⟩
  · simpa only [decoder,fromGraph,Nat.unpair_pair,eu] using h.get
  · simpa only [decoder,fromGraph,Nat.unpair_pair,eu] using h.exactCoeff
  · simpa only [decoder,fromGraph,Nat.unpair_pair,ev] using h.stop
  · simpa only [decoder,fromGraph,Nat.unpair_pair,ev] using h.tail

def Accepts (e : ℕ) (X : Pt → Pt) := X 0 = 0 ∧ ∃ A, ExactName decoder e A X

def Domain (e : ℕ) := ∃ X, Accepts e X
def Stable (e : ℕ) := ∃ X, Accepts e X ∧ ODE.GAS X

theorem Accepts.unique {e : ℕ} {X Y : Pt → Pt} (hx : Accepts e X) (hy : Accepts e Y) :
    X = Y := by
  obtain ⟨A,hA⟩ := hx.2
  obtain ⟨B,hB⟩ := hy.2
  have he : A = B := by
    funext ⟨i,j⟩
    obtain ⟨v,hv⟩ := hA.get i j
    exact (hA.exactCoeff _ _ _ hv).symm.trans (hB.exactCoeff _ _ _ hv)
  subst B
  exact funext fun x => (hA.represents x).unique (hB.represents x)

theorem Accepts.stable {e : ℕ} {X : Pt → Pt} (hx : Accepts e X) :
    Stable e ↔ ODE.GAS X := by
  constructor
  · rintro ⟨Y,hy,hg⟩
    exact hy.unique hx ▸ hg
  · exact fun hg => ⟨X,hx,hg⟩

theorem universal_upper : Upper Scalar.PiTwo Domain Stable := by
  classical
  have hex (e : ℕ) : ∃ X, Domain e → Accepts e X := by
    by_cases h : Domain e
    · obtain ⟨X,hx⟩ := h
      exact ⟨X,fun _ => hx⟩
    · exact ⟨0,fun hd => (h hd).elim⟩
  choose X hx using hex
  obtain ⟨Q,hQ,he⟩ := gas_upper (X := X) (D := Domain) (p := decoder)
    (fun i hi => (hx i hi).2) (fun i hi => (hx i hi).1)
  exact ⟨Q,hQ,fun i hi => (he i hi).trans (hx i hi).stable.symm⟩

end Plane.Euler.Net.Series
