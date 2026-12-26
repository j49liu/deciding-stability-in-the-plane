import Plane.PadFlow

/-! # Stability and attraction for the padded vector field -/
noncomputable section
namespace Plane.Pad
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem basin (n : ℕ) (F : E → E) (z : E × Extra n) :
    ODE.Basin (field n F) z ↔ ODE.Basin F z.1 := by
  constructor
  · rintro ⟨γ,hγ,h⟩
    exact ⟨_,(project hγ).1,h.fst_nhds⟩
  rintro ⟨γ,hγ,h⟩
  exact ⟨_,lift hγ z.2,h.prodMk_nhds (decay_limit _)⟩

theorem ls (n : ℕ) (F : E → E) : ODE.LS (field n F) ↔ ODE.LS F := by
  constructor
  · intro h ε hε
    obtain ⟨δ,hδ,hd⟩ := h ε hε
    refine ⟨δ,hδ,fun x hx => ?_⟩
    obtain ⟨⟨γ,hγ⟩,hbound⟩ := hd (x,0) (by simpa [Prod.norm_def,hδ] using hx)
    refine ⟨⟨_,(project hγ).1⟩,fun η hη t ht => ?_⟩
    have hb := hbound _ (lift hη 0) t ht
    rw [Prod.norm_def] at hb
    exact (max_lt_iff.mp hb).1
  intro h ε hε
  obtain ⟨δ,hδ,hd⟩ := h ε hε
  refine ⟨min δ ε,lt_min hδ hε,fun x hx => ?_⟩
  rw [Prod.norm_def,max_lt_iff] at hx
  obtain ⟨⟨γ,hγ⟩,hbound⟩ := hd x.1 (lt_min_iff.mp hx.1).1
  refine ⟨⟨_,lift hγ x.2⟩,fun η hη t ht => ?_⟩
  obtain ⟨hu,hv⟩ := project hη
  rw [Prod.norm_def,max_lt_iff,hv t ht]
  exact ⟨hbound _ hu t ht,(decay_small _ ht).trans_lt (lt_min_iff.mp hx.2).2⟩

theorem las (n : ℕ) (F : E → E) : ODE.LAS (field n F) ↔ ODE.LAS F := by
  simp only [ODE.LAS,ls,basin]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨δ,hδ,hd⟩
    exact ⟨δ,hδ,fun x hx => hd (x,0) (by simpa [Prod.norm_def,hδ] using hx)⟩
  rintro ⟨δ,hδ,hd⟩
  refine ⟨δ,hδ,fun x hx => hd _ ?_⟩
  rw [Prod.norm_def] at hx
  exact (max_lt_iff.mp hx).1

theorem gas (n : ℕ) (F : E → E) : ODE.GAS (field n F) ↔ ODE.GAS F := by
  simp only [ODE.GAS,ls,basin]
  exact and_congr_right fun _ => ⟨fun h x => h (x,0),fun h x => h x.1⟩

end Plane.Pad
