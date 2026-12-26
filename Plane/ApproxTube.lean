import Plane.Majorant
import Plane.Approx

/-!
# Complex neighborhoods uniform in the input parameter

All real centers in the requested cube share one exponent. A factor
1 + t controls the loss of radius near the singular set.
-/
noncomputable section
namespace Plane.Approx
open Euler.Net Tame

def embed : Pt →L[ℝ] Z :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

@[simp] theorem embed_apply (x : Pt) (i : Fin 2) : embed x i = (x i : ℂ) := rfl

theorem embed_norm : ‖embed‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  rw [embed_apply,Complex.norm_real]
  exact norm_le_pi_norm x i

abbrev Center := ℕ × ℕ × Pt

def domain (D : ℕ → Set Pt) : Set Center := {c | c.2.2 ∈ D c.1 ∧ ‖c.2.2‖ ≤ (c.2.1:ℝ)}
def scale (t : ℕ → Pt → ℝ) (c : Center) := (2+(c.1:ℝ)+c.2.1) * (1+t c.1 c.2.2)
def insert (c : Center) := embed c.2.2

structure Weight (D : ℕ → Set Pt) (t : ℕ → Pt → ℝ) : Prop where
  nonneg : ∀ e, ∀ x ∈ D e, 0 ≤ t e x

variable {D : ℕ → Set Pt} {t : ℕ → Pt → ℝ}

theorem Weight.lower (h : Weight D t) (c : Center) (hc : c ∈ domain D) :
    2+(c.1:ℝ)+c.2.1 ≤ scale t c :=
  le_mul_of_one_le_right (by positivity) (by linarith [h.nonneg _ _ hc.1])

theorem Weight.large (h : Weight D t) : ∀ c ∈ domain D, 2 ≤ scale t c :=
  fun c hc => le_trans (by linarith [Nat.cast_nonneg (α := ℝ) c.1,Nat.cast_nonneg (α := ℝ) c.2.1]) (h.lower c hc)

/-- Real expressions whose complex continuations have a polynomial
bound on shrinking neighborhoods at all admissible centers. -/
def Tube (D : ℕ → Set Pt) (t : ℕ → Pt → ℝ) (f : ℕ → Pt → ℝ) :=
  ∃ g : ℕ → Z → ℂ, (∀ e x, g e (embed x) = (f e x : ℂ)) ∧
    Family (domain D) (scale t) insert (fun c => g c.1)

namespace Tube
variable {f g : ℕ → Pt → ℝ} (h : Weight D t)
include h

theorem const (a : ℝ) : Tube D t (fun _ _ => a) :=
  ⟨fun _ _ => (a:ℂ),fun _ _ => rfl,family_const h.large _⟩

theorem coord (i : Fin 2) : Tube D t (fun _ x => x i) := by
  refine ⟨fun _ w => w i,fun _ _ => rfl,family_coord h.large i ⟨1,?_⟩⟩
  intro c hc
  rw [pow_one,insert,embed_apply,Complex.norm_real]
  exact (norm_le_pi_norm c.2.2 i).trans (hc.2.trans
    (le_trans (le_add_of_nonneg_left (by positivity)) (h.lower c hc)))

theorem param : Tube D t (fun e _ => (e:ℝ)) := by
  refine ⟨fun e _ => ((e:ℝ):ℂ),fun _ _ => rfl,?_⟩
  apply family_parameter h.large (a := fun c => ((c.1:ℝ):ℂ))
  refine ⟨1,fun c hc => ?_⟩
  rw [pow_one,Complex.norm_real,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) c.2.1]) (h.lower c hc)

theorem add (hf : Tube D t f) (hg : Tube D t g) : Tube D t (fun e x => f e x + g e x) := by
  obtain ⟨a,ha,hA⟩ := hf
  obtain ⟨b,hb,hB⟩ := hg
  exact ⟨fun e w => a e w + b e w,fun e x => by simp [ha,hb],hA.add h.large hB⟩

theorem sub (hf : Tube D t f) (hg : Tube D t g) : Tube D t (fun e x => f e x - g e x) := by
  obtain ⟨a,ha,hA⟩ := hf
  obtain ⟨b,hb,hB⟩ := hg
  exact ⟨fun e w => a e w - b e w,fun e x => by simp [ha,hb],hA.sub h.large hB⟩

theorem mul (hf : Tube D t f) (hg : Tube D t g) : Tube D t (fun e x => f e x * g e x) := by
  obtain ⟨a,ha,hA⟩ := hf
  obtain ⟨b,hb,hB⟩ := hg
  exact ⟨fun e w => a e w * b e w,fun e x => by simp [ha,hb],hA.mul h.large hB⟩

theorem pow (hf : Tube D t f) (m : ℕ) : Tube D t (fun e x => f e x ^ m) := by
  obtain ⟨a,ha,hA⟩ := hf
  exact ⟨fun e w => a e w ^ m,fun e x => by simp [ha],hA.pow h.large m⟩

theorem inv (hf : Tube D t f)
    (hl : ∃ m : ℕ, ∀ c ∈ domain D, (scale t c ^ m)⁻¹ ≤ |f c.1 c.2.2|) :
    Tube D t (fun e x => (f e x)⁻¹) := by
  obtain ⟨a,ha,hA⟩ := hf
  refine ⟨fun e w => (a e w)⁻¹,fun e x => by simp [ha],hA.inv h.large ?_⟩
  simpa only [insert,ha,Complex.norm_real,Real.norm_eq_abs] using hl

theorem sin (hf : Tube D t f) : Tube D t (fun e x => Real.sin (f e x)) := by
  obtain ⟨a,ha,hA⟩ := hf
  exact ⟨fun e w => Complex.sin (a e w),fun e x => by simp [ha],
    hA.sin h.large (fun c _ => by simp [insert,ha])⟩

theorem sine {P : ℕ → Pt → ℝ} (hp : Sine P) (hf : Tube D t f) :
    Tube D t (fun e x => P e (fun _ => f e x)) := by
  induction hp with
  | const z => exact const h _
  | param => exact param h
  | coord => exact hf
  | add _ _ ih ig => exact ih.add h ig
  | mul _ _ ih ig => exact ih.mul h ig
  | sin _ _ ih => exact ih.sin h

end Tube
end Plane.Approx
