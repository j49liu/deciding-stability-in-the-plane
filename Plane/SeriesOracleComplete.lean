import Plane.SeriesOracleUniversal
import Plane.SeriesOraclePrograms
import Plane.Uniform

/-!
# The global problem for entire Taylor programs

The two reductions compile both coordinates to one ordinary natural
index of the decoder. Every index produced is valid, also in the
nonhalting cases. The upper predicate may behave arbitrarily off
the promised domain.
-/
noncomputable section
namespace Plane.Euler.Net.Series
open Plane.Interpolation Plane.Jet

theorem cart_program {f : ℕ → Fn} {a : ℕ → ℝ → ℝ}
    (h : TaylorData f) (he : ∀ e s, (a e s : ℂ) = f e s) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e, Accepts (g e) (cart (a e)) := by
  obtain ⟨p,hp⟩ := names h he
  obtain ⟨g,hg,ht⟩ := recode p
  exact ⟨g,hg,fun e => ⟨cart_origin _,_,ht _ _ _ (hp e)⟩⟩

variable (p : Instance)

/-- The optional family with the common global Lipschitz bound. -/
theorem uniform_codes :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      Accepts (g e) (cart (-Uniform.radial p.w e)) ∧
      (Stable (g e) ↔ Index.Total e) := by
  obtain ⟨g,hg,h⟩ := cart_program (a := fun e => -Uniform.radial p.w e)
    (Uniform.signed_program p.w) (Uniform.signed_real p.w)
  refine ⟨g,hg,fun e => ⟨h e,(h e).stable.trans ((cart_gas _).trans ?_)⟩⟩
  exact (Uniform.gas p.w e).trans (p.total e).symm

private theorem signed_data : TaylorData (fun e => -extension p.w e) := by
  refine ⟨(profile_data p.w).neg.entire,(profile_data p.w).neg.coeff,
    fun z => Majorant.profileN z.1 z.2.1 z.2.2,Majorant.profileN_pr,?_⟩
  intro e n d N h
  refine Majorant.tail_of_exp (q := Majorant.profileSize e (2*(n+1)))
    ((profile_data p.w).neg.entire e) (fun z hz => ?_) h
  rw [Pi.neg_apply,norm_neg]
  exact Majorant.extension_le p.w e hz

/-- The original fields with the unmodified interpolation profile. -/
theorem original_codes :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      Accepts (g e) (cart (-profile p.w e)) ∧
      (Stable (g e) ↔ Index.Total e) := by
  obtain ⟨g,hg,h⟩ := cart_program (a := fun e => -profile p.w e) (signed_data p)
    (by intro e s; simp [extends_real])
  refine ⟨g,hg,fun e => ⟨h e,(h e).stable.trans ((cart_gas _).trans ?_)⟩⟩
  exact (gas_iff p.w e).trans (p.total e).symm

theorem gas_complete :
    Upper Scalar.PiTwo Domain Stable ∧ Hard Scalar.PiTwo Domain Stable := by
  obtain ⟨p⟩ := exists_instance
  obtain ⟨g,hg,he⟩ := uniform_codes p
  refine ⟨universal_upper,fun Q hQ => ?_⟩
  obtain ⟨f,hf,h⟩ := Index.total_complete.2 Q hQ
  exact ⟨g ∘ f,hg.to_comp.comp hf,fun e => ⟨⟨_,(he _).1⟩,(h e).trans (he _).2.symm⟩⟩

end Plane.Euler.Net.Series
