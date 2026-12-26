import Plane.SlitSelect

/-! # Computing a radius for the first-return test -/
noncomputable section
namespace Plane.Slit
open Euler Euler.Net Probe Scalar Numeric Monodromy Set

variable {D : ℕ → Prop} {f b : ℕ → Evolution ℂ} {F H : ℕ → ℂ → ℂ}
    {v : ℕ → ℂ} {R : ℕ → ℝ}

structure Disks (D : ℕ → Prop) (f b : ℕ → Evolution ℂ) (F H : ℕ → ℂ → ℂ)
    (v : ℕ → ℂ) (R : ℕ → ℝ) : Prop where
  field : System (fun i _ => D i) f F
  unit : K (UnitDomain D) (fun i _ => v i)
  known : Known (UnitDomain D) (fun i _ => R i)
  pos : ∀ i, D i → 0 < R i
  forward : ∀ i, D i → Disk (f i) (b i) (F i) (v i) (R i)
  backward : ∀ i, D i → Disk (b i) (f i) (H i) (v i) (R i)
  orientation : ∀ i, D i → ∀ r ∈ Ioc 0 (R i), 0 < Cycle.speed (F i) (v i) (pt (v i) r)

theorem Disks.radius (s : Disks D f b F H v R) :
    ∃ a : ℕ → ℝ, Known (UnitDomain D) (fun i _ => a i) ∧
      ∀ i, D i → Seed (f i) (F i) (v i) (R i) (a i) := by
  have h₁ := Primrec.fst (α := ℕ) (β := Triple)
  have hs := (s.field.weaken (D' := UnitDomain D) (fun _ _ h => h.1)).precomp h₁
  obtain ⟨A,hA,h⟩ := (disk_test (d := UnitDomain fun p : ℕ × Triple => D p.1)
    hs (s.unit.precomp h₁) (s.known.precomp h₁) .snd (fun _ _ h => h.2)).compact
  have he (i : ℕ) (hi : D i) (q : Triple) :
      A (i,q) ↔ Good (f i) (v i) (R i) (early q) (left q) (right q) :=
    (h (i,q) hi).trans (disk_iff _ _ (s.pos i hi) _)
  have hex (i : ℕ) (hi : D i) : ∃ q, A (i,q) := by
    obtain ⟨r,hr⟩ := seed_exists (s.forward i hi) (s.backward i hi) (s.pos i hi)
      (s.orientation i hi)
    obtain ⟨m,u,hc⟩ := hr.rational (s.forward i hi).solves
    refine ⟨(Window.ofRat r,Window.ofRat m,Window.ofRat u),(he i hi _).mpr ?_⟩
    simpa only [early,left,right,← Window.coe_toRat,Window.toRat_ofRat] using hc
  obtain ⟨q,hq,hk⟩ := select hA hex (Primrec.fst (α := QCode) (β := QCode × QCode))
  exact ⟨fun i => early (q i),hk,fun i hi =>
    ((he i hi _).mp (hq i hi)).seed (s.forward i hi) (s.orientation i hi)⟩

end Plane.Slit
