import Plane.SlitSeed
import Plane.SlitSearch

/-! # Checking that a return stays strictly inside a disk -/
noncomputable section
namespace Plane.Slit
open Euler Euler.Net Probe Scalar Numeric Set

def Ordered (q : Triple) := 0 < early q ∧ 0 < left q ∧ left q < right q

theorem ordered_pr : PrimrecPred Ordered := by
  have h₁ : Primrec (fun c : Triple => c.2.1) := Primrec.fst.comp .snd
  have h₂ : Primrec (fun c : Triple => c.2.2) := Primrec.snd.comp .snd
  exact ((ltQ_pr.comp (.const (natQ 0)) .fst).and
    ((ltQ_pr.comp (.const (natQ 0)) h₁).and (ltQ_pr.comp h₁ h₂))).of_eq
      fun _ => by simp [ltQ_iff,Ordered,early,left,right]

def CheckDisk (f : Evolution ℂ) (v : ℂ) (R : ℝ) (q : Triple) (x : Pt) :=
  let z := pt v (early q)
  let t := Angular.sample 0 (right q) x
  let s := Angular.sample (left q) (right q) x
  Ordered q ∧ (f.live z t ∧ ‖f.run z t‖^2 < R*R) ∧
    (f.live z s ∧ 0 < proj v (f.run z s)) ∧
    (f.live z (left q) ∧ side v (f.run z (left q)) < 0) ∧
    (f.live z (right q) ∧ 0 < side v (f.run z (right q)))

theorem disk_iff (f : Evolution ℂ) (v : ℂ) {R : ℝ} (hR : 0 < R) (q : Triple) :
    (∀ x, ‖x‖ ≤ 1 → CheckDisk f v R q x) ↔ Good f v R (early q) (left q) (right q) := by
  constructor
  · intro h
    obtain ⟨⟨hr,hm,hu⟩,_,_,h₁,h₂⟩ := h 0 (by simp)
    refine ⟨hr,?_,hu,hm,h₁.2,h₂.2,?_⟩
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := Angular.sample_onto (hm.trans hu) ht
      obtain ⟨hl,hs⟩ := (h x hx).2.1
      exact ⟨hl,lt_of_pow_lt_pow_left₀ 2 hR.le (by rw [sq R]; exact hs)⟩
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := Angular.sample_onto hu ht
      obtain ⟨hl,hp⟩ := (h x hx).2.2.1
      exact ⟨hl,hp,trivial⟩
  rintro ⟨hr,h,hu,hm,h₁,h₂,hp⟩ x hx
  obtain ⟨ht,hs⟩ := h _ (Angular.interval_sample (hm.trans hu) hx)
  obtain ⟨hl,hv,_⟩ := hp _ (Angular.interval_sample hu hx)
  exact ⟨⟨hr,hm,hu⟩,⟨ht,by rw [← sq]; exact pow_lt_pow_left₀ hs (norm_nonneg _) (by decide)⟩,
    ⟨hl,hv⟩,⟨(hp _ (left_mem_Icc.mpr hu.le)).1,h₁⟩,⟨(hp _ (right_mem_Icc.mpr hu.le)).1,h₂⟩⟩

variable {α : Type} [Primcodable α] {d : Region α}
    {f : α → Evolution ℂ} {F : α → ℂ → ℂ}
    {v : α → ℂ} {R : α → ℝ} {q : α → Triple}

theorem disk_test (s : System d f F)
    (hv : K d (fun i _ => v i)) (hR : Known d (fun i _ => R i))
    (hq : Primrec q) (hd : ∀ i x, d i x → ‖x‖ ≤ 1) :
    Tested d (fun i x => CheckDisk (f i) (v i) (R i) (q i) x) := by
  have hg : Tested d (fun i _ => Ordered (q i)) :=
    Tested.const (ordered_pr.comp hq).computablePred.to_re
  refine hg.guard ?_
  let d' := fun i x => d i x ∧ Ordered (q i)
  have h₀ : Known d' (fun i _ => early (q i)) := Known.const (Primrec.fst.comp hq)
  have h₁ : Known d' (fun i _ => left (q i)) := Known.const (Primrec.fst.comp (Primrec.snd.comp hq))
  have h₂ : Known d' (fun i _ => right (q i)) := Known.const (Primrec.snd.comp (Primrec.snd.comp hq))
  have hm i x (h : d' i x) := h.2.2.1
  have hu i x (h : d' i x) := h.2.2.2
  have s' := s.weaken (D' := d') (fun _ _ h => h.1)
  have hv' := hv.weaken (D' := d') (fun _ _ h => h.1)
  have hz := h₀.complex.mul hv'
  obtain ⟨ha,hz₁⟩ := s'.run hz (known_sample Known.zero h₂) (fun i x h =>
    (Angular.interval_sample ((hm _ _ h).trans (hu _ _ h)) (hd _ _ h.1)).1)
  obtain ⟨hb,hz₂⟩ := s'.run hz (known_sample h₁ h₂) (fun i x h =>
    (hm i x h).le.trans (Angular.interval_sample (hu i x h) (hd _ _ h.1)).1)
  refine Tested.and (ha.guard (hz₁.normSq.lt ((hR.mul hR).weaken (fun _ _ h => h.1.1)))) ?_
  refine Tested.and (hb.guard (hz₂.mul (hv'.conj.weaken (fun _ _ h => h.1))).1.pos) ?_
  exact (each_test s' hv' h₀ h₁ (fun _ _ h => (hm _ _ h).le) true 3).and
    (each_test s' hv' h₀ h₂ (fun _ _ h => ((hm _ _ h).trans (hu _ _ h)).le) true 4)

end Plane.Slit
