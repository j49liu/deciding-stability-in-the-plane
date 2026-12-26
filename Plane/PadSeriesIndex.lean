import Plane.PadSeriesCode

/-! # Indexing arbitrary exact Taylor programs in the product dimension -/
noncomputable section
namespace Plane.Pad.Power
open Euler Rates.Universal Encodable

variable {n : ℕ}

private def packed {α : Type} [Primcodable α] (x : α) := encode x

private theorem graph_re {R : ℕ → ℕ → Prop} (hr : Scalar.Enumerable R)
    (α : Type) [Primcodable α] {g : ℕ → ℕ} (hg : Primrec g) :
    REPred (fun p : ℕ × α => R (g p.1) (packed p.2)) := by
  have ht : Primrec (fun p : ℕ × α => (g p.1,encode p.2)) :=
    (hg.comp .fst).pair (Primrec.encode.comp .snd)
  have hh := pre (P := fun t : ℕ × ℕ => R t.1 t.2) hr ht
  exact hh

private def source (n : ℕ) {Y : ℕ → ℕ → Prop} (hr : Scalar.Enumerable Y) : Program n where
  coeff e k v := Y e.unpair.1 (packed (k,v))
  cutoff e R d M := Y e.unpair.2 (packed (R,d,M))
  coeff_re := by
    have hh := graph_re hr (Multi n × VectorCode n) (g := fun i => i.unpair.1) (Primrec.fst.comp .unpair)
    simp only [Prod.mk.eta]
    exact hh
  cutoff_re := by
    have hh := graph_re hr (ℕ × ℕ × ℕ) (g := fun i => i.unpair.2) (Primrec.snd.comp .unpair)
    simp only [Prod.mk.eta]
    exact hh

def decoder (n : ℕ) := source n enumerable

private theorem specialize {α : Type} [Primcodable α] [Inhabited α] {P : ℕ → α → Prop}
    (hp : REPred (fun t : ℕ × α => P t.1 t.2)) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e a, P e a ↔ U (f e) (encode a) := by
  have h : Scalar.Enumerable (fun e k => P e ((decode (α := α) k).getD default)) := by
    have hq : Primrec (fun p : ℕ × ℕ => (p.1,(decode (α := α) p.2).getD default)) :=
      Primrec.fst.pair (Primrec.option_getD.comp (Primrec.decode.comp .snd) (.const default))
    exact pre hp hq
  obtain ⟨f,hf,he⟩ := universal h
  exact ⟨f,hf,fun e a => by simpa only [encodek,Option.getD_some] using he e (encode a)⟩

theorem index (p : Program n) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e A F, ExactName p e A F → ExactName (decoder n) (f e) A F := by
  obtain ⟨a,ha,he⟩ := specialize (P := fun e (z : Multi n × VectorCode n) => p.coeff e z.1 z.2) p.coeff_re
  obtain ⟨b,hb,hb'⟩ := specialize (P := fun e (z : ℕ × ℕ × ℕ) => p.cutoff e z.1 z.2.1 z.2.2) p.cutoff_re
  refine ⟨fun e => Nat.pair (a e) (b e),Primrec₂.natPair.comp ha hb,fun e A F h => ?_⟩
  have hi (k v) : (decoder n).coeff (Nat.pair (a e) (b e)) k v ↔ p.coeff e k v := by
    simpa only [decoder,source,packed,Nat.unpair_pair] using (he e (k,v)).symm
  have hj (R d M) : (decoder n).cutoff (Nat.pair (a e) (b e)) R d M ↔ p.cutoff e R d M := by
    simpa only [decoder,source,packed,Nat.unpair_pair] using (hb' e (R,d,M)).symm
  exact ⟨h.represents,by simpa only [hi] using h.get,by simpa only [hi] using h.exactCoeff,
    by simpa only [hj] using h.stop,by simpa only [hj] using h.tail⟩

def Accepts (e : ℕ) (X : Net.Pt × Extra n → Net.Pt × Extra n) :=
  X 0 = 0 ∧ ∃ A, ExactName (decoder n) e A X

def Domain (n e : ℕ) := ∃ X, Accepts (n := n) e X

def Stable (n e : ℕ) := ∃ X, Accepts (n := n) e X ∧ ODE.GAS X

theorem Accepts.unique {e : ℕ} {X Y : Net.Pt × Extra n → Net.Pt × Extra n}
    (hx : Accepts e X) (hy : Accepts e Y) : X = Y := by
  obtain ⟨A,hA⟩ := hx.2
  obtain ⟨B,hB⟩ := hy.2
  have he : A = B := by
    funext k
    obtain ⟨v,hv⟩ := hA.get k
    exact (hA.exactCoeff _ _ hv).symm.trans (hB.exactCoeff _ _ hv)
  subst B
  exact funext fun x => (hA.represents x).unique (hB.represents x)

theorem Accepts.stable {e : ℕ} {X : Net.Pt × Extra n → Net.Pt × Extra n}
    (hx : Accepts e X) : Stable n e ↔ ODE.GAS X := by
  constructor
  · rintro ⟨Y,hy,hg⟩
    exact hy.unique hx ▸ hg
  exact fun hg => ⟨X,hx,hg⟩

end Plane.Pad.Power
