import Plane.AdaptTables
import Plane.RatioBridge

/-!
# Finite certificates for a sequence of point blow-ups

An entry names a centered chart by its Taylor program and its incident
divisor flags. It either stops at an adapted chart or specifies a finite
table on the next exceptional curve. References are always to smaller
ranks. Reading from the root and omitting repeated references gives
a finite tree of charts, even if the certificate contains unused entries.
-/
noncomputable section
namespace Plane.Foliate.Adapt
open Euler BlowupJet Eigen
open Resolve (Jet)

abbrev Row := ℕ × Input × Bool × Table
abbrev Plan := List Row
abbrev Certificate := ℕ × Table × Plan

def Fan (t : Table) (e : ℕ) (P : Bool → ℕ → Prop) :=
  Table.Valid e false t ∧ P false origin ∧ P true origin ∧
    ∀ i < t.2.2.1.length, P false (t.2.2.1.getD i (0,0)).1

def Below (L : Plan) (n : ℕ) (p : Input) :=
  ∃ r ∈ L, r.1 < n ∧ r.2.1 = p

def Pass (Z : Input → Prop) (L : Plan) (r : Row) :=
  (r.2.2.1 = false ∧ Z r.2.1) ∨ (r.2.2.1 = true ∧
    Fan r.2.2.2 r.2.1.2.2.2 (fun s a =>
      check s (Below L r.1) (request s (r.2.1,a))))

def Valid (Z : Input → Prop) (L : Plan) := ∀ r ∈ L, Pass Z L r

def Certificate.Valid (Z : Input → Prop) (e : ℕ) (c : Certificate) :=
  Adapt.Valid Z c.2.2 ∧ Fan c.2.1 e (fun s a => check s (Below c.2.2 c.1) (false,false,e,a))

variable {P Q : Bool → ℕ → Prop} {t : Table} {e n : ℕ} {X Y Z : Input → Prop}
    {r : Row} {L M : Plan} {s : Bool} {p : ChildInput}

theorem Fan.mono (h : Fan t e P) (hp : ∀ s a, P s a → Q s a) : Fan t e Q :=
  ⟨h.1,hp _ _ h.2.1,hp _ _ h.2.2.1,fun i hi => hp _ _ (h.2.2.2 i hi)⟩

theorem Fan.scan (h : Fan t e P) : Scan e P := by
  refine ⟨h.2.1,h.2.2.1,t.1,t.2.2.1,?_,h.2.2.2⟩
  have hu := h.1.1
  cases ht : t.2.1 <;> rw [ht] at hu
  · exact .inr hu
  · exact .inl hu

theorem fan_exists (h : Scan e P) : ∃ t, Fan t e P := by
  obtain ⟨a,b,m,L,hi,hr⟩ := h
  obtain ⟨w,hw⟩ := Grid.exists_full L
  rcases hi with h|h
  · exact ⟨(m,true,L,w),⟨h,hw⟩,a,b,hr⟩
  · exact ⟨(m,false,L,w),⟨h,hw⟩,a,b,hr⟩

theorem check_mono (h : check s X p) (hy : ∀ i, X i → Y i) : check s Y p := by
  obtain ⟨b,x,hb,hx,hi⟩ := h
  exact ⟨b,x,hb,hx,hy _ hi⟩

theorem Below.mono {i : Input} (h : Below L n i) (hu : L ⊆ M) : Below M n i := by
  obtain ⟨r,hr,hs⟩ := h
  exact ⟨r,hu hr,hs⟩

theorem Pass.mono (h : Pass Z L r) (hu : L ⊆ M) : Pass Z M r := by
  rcases h with h|⟨hb,h⟩
  · exact .inl h
  exact .inr ⟨hb,h.mono (fun _ _ hp => check_mono hp (fun _ hx => hx.mono hu))⟩

theorem Valid.append (h : Valid Z L) (hm : Valid Z M) : Valid Z (L++M) := by
  intro r hr
  rcases List.mem_append.mp hr with h'|h'
  · exact (h _ h').mono (by simp)
  · exact (hm _ h').mono (by simp)

theorem Valid.sound (h : Valid Z L) (n : ℕ) :
    ∀ i, Below L n i → ((extend Z)^[n] Z) i := by
  induction n with
  | zero =>
    rintro _ ⟨r,_,hr,_⟩
    exact (Nat.not_lt_zero _ hr).elim
  | succ n ih =>
    rintro _ ⟨r,hr,hn,rfl⟩
    rw [Function.iterate_succ_apply']
    rcases h r hr with ⟨_,ht⟩|⟨_,hp⟩
    · exact Or.inl ht
    refine Or.inr ((hp.mono (Q := fun s a => check s (((extend Z)^[n] Z))
      (request s (r.2.1,a))) ?_).scan)
    intro s a ha
    apply check_mono ha
    rintro j ⟨u,hu,hu',he⟩
    exact ih j ⟨u,hu,hu'.trans_le (Nat.le_of_lt_succ hn),he⟩

theorem Certificate.sound {c : Certificate} (h : c.Valid Z e) :
    atRoot ((extend Z)^[c.1] Z) e :=
  (h.2.mono (Q := fun s a => check s ((extend Z)^[c.1] Z) (false,false,e,a))
    (fun _ _ hp => check_mono hp (h.1.sound _))).scan

end Plane.Foliate.Adapt
