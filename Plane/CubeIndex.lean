import Plane.CubeDataUpper
import Rates.Universal

/-!
# A single space of indices for effective smooth vector fields

A name encodes one program per component. Each enumerates a relation on
box radii, derivative words, precisions and finite tables. The relation
may return more than one table. The validity conditions ensure that the
field is unique in spite of this freedom.
-/
noncomputable section
namespace Plane.Euler.Cube.Data
open Rates.Universal
open scoped ContDiff

variable {n : ℕ}

abbrev Request (n : ℕ) := ℕ × List (Fin n) × ℕ

def programs (n k : ℕ) := (@Encodable.decode (Fin n → ℕ)
  Primcodable.toEncodable k).getD (fun _ => 0)

theorem programs_pr (n : ℕ) : Primrec (programs n) :=
  Primrec.option_getD.comp .decode (.const _)

private def packed {α : Type} [Primcodable α] (a : α) := Encodable.encode a

private theorem universal_graph {α β : Type} [Primcodable α] [Primcodable β]
    {R : ℕ → ℕ → Prop} (hr : Scalar.Enumerable R)
    {g : α → ℕ} {t : α → β} (hg : Primrec g) (ht : Primrec t) :
    REPred (fun p => R (g p) (packed (t p))) := by
  have hx : Primrec (fun p => (g p,packed (t p))) := hg.pair (Primrec.encode.comp ht)
  exact pre (P := fun z : ℕ × ℕ => R z.1 z.2) hr hx

private theorem recode {α : Type} [Primcodable α] [Inhabited α]
    {P : ℕ → α → Prop} (h : REPred (fun p : ℕ × α => P p.1 p.2)) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e q, P e q ↔ U (f e) (packed q) := by
  let read (k : ℕ) := (Encodable.decode (α := α) k).getD default
  have hr : Primrec read := Primrec.option_getD.comp .decode (.const _)
  have he : Scalar.Enumerable (fun e k => P e (read k)) :=
    pre h (Primrec.fst.pair (hr.comp .snd))
  obtain ⟨f,hf,he⟩ := universal he
  exact ⟨f,hf,fun e q => by simpa [read,packed] using he e (Encodable.encode q)⟩

private def source (i : Fin n) {R : ℕ → ℕ → Prop} (hr : Scalar.Enumerable R) : Source n where
  read p a := R (programs n p.1 i) (packed (p.2,a))
  re := by
    have hk := Primrec.fst.comp (Primrec.fst (α := Query n) (β := Answer))
    have hg := Primrec.fin_app.comp ((programs_pr n).comp hk) (.const i)
    have ht : Primrec (fun p : Query n × Answer => (p.1.2,p.2)) :=
      (Primrec.snd.comp .fst).pair .snd
    exact universal_graph hr hg ht

def decoder (i : Fin n) : Source n := source i enumerable

theorem specialize (s : Source n) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e q a,
      s.read (e,q) a ↔ U (f e) (packed (q,a)) := by
  have hh : REPred (fun p : ℕ × Request n × Answer => s.read (p.1,p.2.1) p.2.2) :=
    pre (P := fun z : Query n × Answer => s.read z.1 z.2)
      (f := fun p : ℕ × Request n × Answer => ((p.1,p.2.1),p.2.2))
      s.re ((Primrec.fst.pair (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd))
  obtain ⟨f,hf,he⟩ := recode (P := fun e (q : Request n × Answer) => s.read (e,q.1) q.2) hh
  exact ⟨f,hf,fun e q a => he e (q,a)⟩

def Accepts (e : ℕ) (X : V n → V n) :=
  X 0 = 0 ∧ ContDiff ℝ ∞ X ∧ ∀ i, Good (decoder i) e (fun x => X x i)

theorem index {F : ℕ → V n → V n} (hu : ∀ i, Uniform (fun e x => F e x i))
    (hs : ∀ e, ContDiff ℝ ∞ (F e)) (hz : ∀ e, F e 0 = 0) :
    ∃ v : ℕ → ℕ, Primrec v ∧ ∀ e, Accepts (v e) (F e) := by
  choose s h using fun i => of_uniform (hu i)
  choose f hf he using fun i => specialize (s i)
  let g := Function.swap f
  have hg : Primrec g := Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr hf).swap
  let v (e : ℕ) := @Encodable.encode (Fin n → ℕ) Primcodable.toEncodable (g e)
  have hv : Primrec v := Primrec.encode.comp hg
  refine ⟨_,hv,fun e => ⟨hz e,hs e,fun i => ?_⟩⟩
  have hu (q : Request n) (a : Answer) : (decoder i).read (v e,q) a ↔ (s i).read (e,q) a := by
    simp only [decoder,source,programs,v,@Encodable.encodek (Fin n → ℕ) Primcodable.toEncodable,
      Option.getD_some]
    exact (he i e q a).symm
  exact ⟨by simpa only [hu] using (h i e).get,by simpa only [hu] using (h i e).accept⟩

end Plane.Euler.Cube.Data
