import Plane.ScoreFamily

/-!
# One basin and a fixed target ball

An accepted label gives a whole horizontal band in the basin, since
the crossing argument did not use the initial horizontal coordinate.
This strengthens the accepted half of the test-disk assertion.
-/
noncomputable section
namespace Plane.Escape
open Set Real Filter Topology Scalar Rates Heights

def Reaches (F : Pt → Pt) (z : Pt) :=
  ∃ γ, ODE.Solves F z γ ∧ ∃ t, 0 ≤ t ∧ ‖γ t‖ < 1/4

structure Fixed (H : Formula) (M e : ℕ) : Prop extends EscapeFamily H M where
  halting : ∀ j, Universal.U e j ↔ Machine.Predicate j

theorem fixed_exists : ∃ H M e, Fixed H M e := by
  obtain ⟨H,M,h⟩ := escape_theorem
  have h₁ : Enumerable (fun _ j => Machine.Predicate j) := by
    have h' := Partrec.comp Machine.predicate_re
      (Primrec.snd (α := ℕ) (β := ℕ)).to_comp
    exact h'
  obtain ⟨f,_,hf⟩ := Universal.universal h₁
  exact ⟨H,M,f 0,h,fun j => (hf 0 j).symm⟩

def point (j : ℕ) (x : ℝ) : Pt := ![x,(b j:ℝ)]

def ray (l : ℕ) : Pt := ![24,(l:ℝ)]

namespace Fixed
variable {H : Formula} {M e : ℕ} (a : Fixed H M e)

include a

theorem reaches_iff (z : Pt) : Reaches (field M H e) z ↔ ODE.Basin (field M H e) z := by
  constructor
  · rintro ⟨γ,hγ,s,hs,hsmall⟩
    have hx : |γ s 0| ≤ 1/2 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans (by linarith)
    have p := path_of_solves hγ
    have hb := p.small_strip a.score hs (by norm_num : (0:ℝ) < 1/2) le_rfl hx
    have hy := p.bounded_y a.score hs hb
    exact ⟨γ,hγ,tendsto_coordinates.mpr
      ⟨zero_of_square_limit (p.small_y a.score hy),zero_of_square_limit hy⟩⟩
  · rintro ⟨γ,hγ,ht⟩
    have hs : Tendsto (fun t => ‖γ t‖) atTop (𝓝 0) := by simpa using ht.norm
    obtain ⟨t,h₀,h₁⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (hs.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
    exact ⟨γ,hγ,t,h₀,h₁⟩

theorem basin_disk {j : ℕ} {z : Pt} (hz : dist z (point j 24) ≤ 1/1000) :
    ODE.Basin (field M H e) z ↔ Machine.Predicate j := by
  rw [← a.halting, ← test_at]
  apply strip_membership a.score (a.slow e) (n_pos j)
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/1000)] at hz
  exact disk_strip (height j) (by simpa [point,Real.norm_eq_abs] using hz 0)
    (by simpa [point,Real.norm_eq_abs] using hz 1)

theorem basin_band {j : ℕ} (hj : Machine.Predicate j) {z : Pt}
    (hz : |z 1 - b j| ≤ 1/1000) : ODE.Basin (field M H e) z := by
  obtain ⟨γ,hγ⟩ := forward_solves (locallyLipschitz a.score M e) (a.slow e) z
  refine ⟨γ,hγ,tendsto_coordinates.mpr ((path_of_solves hγ).accepted_band a.score
    (n_pos j) ((test_at e j).mpr ((a.halting j).mpr hj)) ?_)⟩
  have hp : (1:ℝ) ≤ b j := by exact_mod_cast b_pos j
  have hh := height j
  rw [abs_le] at hz
  rw [abs_lt] at hh
  rw [hγ.1,abs_of_pos (by linarith : 0 < z 1),abs_le]
  constructor <;> linarith

theorem basin_iff (j : ℕ) :
    ODE.Basin (field M H e) (ray (b j)) ↔ Machine.Predicate j :=
  a.basin_disk (j := j) (by change dist (point j 24) (point j 24) ≤ _; simp)

theorem ray_hard :
    Machine.Predicate ≤₀ (fun l => ODE.Basin (field M H e) (ray l)) ∧
      Machine.Predicate ≤₀ (fun l => Reaches (field M H e) (ray l)) :=
  ⟨⟨b,b_primrec.to_comp,fun j => (a.basin_iff j).symm⟩,
    ⟨b,b_primrec.to_comp,fun j => ((a.reaches_iff _).trans (a.basin_iff j)).symm⟩⟩

theorem designated_complete :
    Index.Complete REPred (fun j => ODE.Basin (field M H e) (ray (b j))) := by
  rw [show (fun j => ODE.Basin (field M H e) (ray (b j))) = Machine.Predicate from
    funext fun j => propext (a.basin_iff j)]
  exact ⟨Machine.predicate_re,fun _ hp => Machine.predicate_re_complete.2 hp⟩

end Fixed
end Plane.Escape
