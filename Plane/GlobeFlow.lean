import Plane.GlobeField

/-! # Complete flows in two inversion charts

The two time orientations commute with inversion on the punctured plane.
A regular trajectory converges to the south pole precisely when it escapes
in the northern chart.
-/
noncomputable section
namespace Plane.Escape.Globe
open Evolution LocalFlow Filter Topology

structure Charts (X Y : ℂ → ℂ) (f b g a : Evolution ℂ) : Prop where
  south_forward : f.Solves X
  south_backward : b.Solves (-X)
  north_forward : g.Solves Y
  north_backward : a.Solves (-Y)
  realizes_south : ODE.Realizes f X
  realizes_north : ODE.Realizes g Y
  backward : Inverted f b a
  forward : Inverted b f g
  reverse : g.Reverses a

variable {X Y : ℂ → ℂ} {f b g a : Evolution ℂ} {H : Formula} {M : ℕ}

theorem charts (h : EscapeFamily H M) (e : ℕ) :
    ∃ f b g a, Charts (south H M e) (north H M e) f b g a := by
  let X := south H M e
  have hz : X 0 = 0 := (south_zero h e 0).mpr rfl
  have hn : (-X) 0 = 0 := by simp [hz]
  obtain ⟨L,hL⟩ := south_lip h e
  have hL' : LipschitzWith L X := hL
  have hx := hL'.locallyLipschitz
  have hy := invField_lipschitz hL' hz
  have h₀ := invField_zero X
  have h₁ : (-invField X) 0 = 0 := by simp
  have hf := evolution_solves_lip hx hz
  have hb := evolution_solves_lip hx.neg hn
  have hg := evolution_solves_lip hy.locallyLipschitz.neg h₁
  have ha := evolution_solves_lip hy.locallyLipschitz h₀
  have cf := complete_of_lipschitz hL' hz hf
  have cb := complete_of_lipschitz hL'.neg hn hb
  have cg := complete_of_lipschitz hy.neg h₁ hg
  have ca := complete_of_lipschitz hy h₀ ha
  have hr := reverses_lip hx hz
  refine ⟨_,_,_,_,hf,hb,hg,?_,realizes_lip hx hz,realizes_lip hy.locallyLipschitz.neg h₁,
    Inverted.of_field hr cf cb ca hb ha hy,?_,(reverses_lip hy.locallyLipschitz h₀).symm⟩
  · rw [north,neg_neg]
    exact ha
  · have he : invField (-X) = -invField X := by
      funext z
      simp only [invField,Pi.neg_apply,inner_neg_right]
      module
    exact Inverted.of_field (X := -X) hr.symm cb cf cg (by simpa using hf)
      (by rwa [he]) (by rw [he]; exact hy.neg)

namespace Charts
variable (c : Charts X Y f b g a)
include c

theorem regular {x : ℂ} (hx : x ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    f.run x t ≠ 0 ∧ g.run (invPoint x) t = invPoint (f.run x t) :=
  ⟨c.backward.reverse.nonzero hx ht (c.backward.original _ _ ht),c.forward.formula _ _ ht⟩

theorem tends_iff {x : ℂ} (hx : x ≠ 0) :
    f.Attracted x ↔ g.Escapes (invPoint x) := by
  constructor
  · intro ht
    have hu : Tendsto (fun t => ‖f.run x t‖) atTop (𝓝[>] (0:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using ht.2.norm
      exact (eventually_ge_atTop (0:ℝ)).mono fun _ h => norm_pos_iff.mpr (c.regular hx h).1
    refine ⟨c.forward.inverted _,(tendsto_inv_nhdsGT_zero.comp hu).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
    rw [(c.regular hx h).2,invPoint_norm]
    rfl
  · intro ht
    refine ⟨c.backward.original _,(invPoint_tendsto ht.2).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
    rw [(c.regular hx h).2,invPoint_twice]

theorem acyclic (he : ∀ x, x ≠ 0 → b.Escapes x) :
    f.Acyclic ∧ g.Acyclic := by
  have hn : a.Acyclic :=
    fun x hx hp => hp.not_attracted hx (c.backward.attracted_all he x)
  refine ⟨c.backward.reverse.acyclic_iff.mpr ?_,c.reverse.acyclic_iff.mpr hn⟩
  rintro x hx ⟨T,hT,_,hr⟩
  exact hn (invPoint x) (mt invPoint_zero_iff.mp hx)
    ⟨T,hT,c.backward.inverted _ _ hT.le,by rw [c.backward.formula _ _ hT.le,hr]⟩

end Charts
end Plane.Escape.Globe
