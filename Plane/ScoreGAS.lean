import Plane.ScoreAccepted
import Plane.ScoreAnnuli
import Plane.Index

/-!
# Stability and escape for the complete integer and sine family

All dynamical predicates in this file refer to integral curves of
the constructed field. No existence, uniqueness or continuation data
are part of the input.
-/
noncomputable section
namespace Plane.Escape
open Real Set Filter Topology Scalar Rates
variable {H : Formula} {U : ℕ → ℕ → Prop} {e M n : ℕ} {z : Pt} {γ : ℝ → Pt}
    (h : BandScore U H) (hs : SlowAnnuli (field M H e))

theorem tendsto_coordinates :
    Tendsto γ atTop (𝓝 0) ↔ Tendsto (fun t => γ t 0) atTop (𝓝 0) ∧
      Tendsto (fun t => γ t 1) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  exact ⟨fun h => ⟨h 0,h 1⟩,fun h i => by fin_cases i; exact h.1; exact h.2⟩

theorem escape_norm (hx : Tendsto (fun t => γ t 0 ^ 2) atTop atTop) :
    Tendsto (fun t => ‖γ t‖) atTop atTop := by
  refine tendsto_atTop.2 fun R => ?_
  filter_upwards [hx.eventually (eventually_ge_atTop (R^2))] with t ht
  have hi := norm_le_pi_norm (γ t) 0
  rw [Real.norm_eq_abs] at hi
  exact (le_abs_self _).trans ((sq_le_sq.mp ht).trans hi)

include h

theorem dichotomy (hγ : ODE.Solves (field M H e) z γ) :
    Tendsto γ atTop (𝓝 0) ∨ ∃ n : ℕ, 1 ≤ n ∧ ¬ U e n ∧
      Tendsto (fun t => ‖γ t‖) atTop atTop ∧
      Tendsto (fun t => |γ t 1|) atTop (𝓝 (π*n)) := by
  rcases (path_of_solves hγ).dichotomy h with hc|⟨n,hn,hu,hx,hy,_⟩
  · exact Or.inl (tendsto_coordinates.mpr hc)
  · exact Or.inr ⟨n,hn,hu,escape_norm hx,hy⟩

theorem strip_outcomes (hγ : ODE.Solves (field M H e) z γ)
    (hn : 1 ≤ n) (hz : Strip n (z 0) (z 1)) :
    (U e n → Tendsto γ atTop (𝓝 0)) ∧
    (¬ U e n → Tendsto (fun t => ‖γ t‖) atTop atTop) := by
  have h₀ : Strip n (γ 0 0) (γ 0 1) := by rwa [hγ.1]
  have p := path_of_solves hγ
  exact ⟨fun hu => tendsto_coordinates.mpr (p.accepted_converge h hn hu h₀),
    fun hu => escape_norm (p.missing_escape h hn hu h₀)⟩

theorem disk_outcomes {b : ℝ} (hn : 1 ≤ n) (hb : |b - π*n - 1/80| < 1/2000)
    (hz : dist z ![24,b] ≤ 1/1000) (hγ : ODE.Solves (field M H e) z γ) :
    (U e n → Tendsto γ atTop (𝓝 0)) ∧
    (¬ U e n → Tendsto (fun t => ‖γ t‖) atTop atTop) := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/1000)] at hz
  exact strip_outcomes h hγ hn (disk_strip hb
    (by simpa [Real.norm_eq_abs] using hz 0) (by simpa [Real.norm_eq_abs] using hz 1))

theorem narrow_convergence (hγ : ODE.Solves (field M H e) z γ) (hz : |z 0| ≤ 1/2) :
    Tendsto γ atTop (𝓝 0) := by
  have p := path_of_solves hγ
  have hb := p.small_strip h (a := 0) le_rfl (by norm_num : (0:ℝ) < 1/2)
    le_rfl (by rwa [hγ.1])
  have ht := p.bounded_y h le_rfl hb
  exact tendsto_coordinates.mpr ⟨zero_of_square_limit (p.small_y h ht),zero_of_square_limit ht⟩

include hs

theorem stable : ODE.LS (field M H e) := by
  intro ε hε
  let δ := min (ε/2) (1/2)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,fun z hz => ⟨forward_solves (locallyLipschitz h M e) hs z,
    fun γ hγ t ht => ?_⟩⟩
  have h₀ (i) : |γ 0 i| ≤ δ := by
    rw [hγ.1,← Real.norm_eq_abs]
    exact (norm_le_pi_norm z i).trans hz.le
  have p := path_of_solves hγ
  have hx := p.small_strip h le_rfl hδ (min_le_right _ _) (h₀ 0) t ht
  have hy := p.anti_abs h (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  refine lt_of_le_of_lt ?_ ((min_le_left _ _).trans_lt (half_lt_self hε) : δ < ε)
  rw [pi_norm_le_iff_of_nonneg hδ.le]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact abs_le_of_sq_le_sq hx hδ.le
  · exact hy.trans (h₀ 1)

theorem strip_membership (hn : 1 ≤ n) (hz : Strip n (z 0) (z 1)) :
    ODE.Basin (field M H e) z ↔ U e n := by
  constructor
  · rintro ⟨γ,hγ,hc⟩
    by_contra hne
    have hesc := (strip_outcomes h hγ hn hz).2 hne
    exact not_tendsto_atTop_of_tendsto_nhds hc.norm hesc
  · intro hu
    obtain ⟨γ,hγ⟩ := forward_solves (locallyLipschitz h M e) hs z
    exact ⟨γ,hγ,(strip_outcomes h hγ hn hz).1 hu⟩

theorem gas_iff : ODE.GAS (field M H e) ↔ ∀ n, 1 ≤ n → U e n := by
  constructor
  · intro hg n hn
    let z : Pt := ![24,π*n+1/80]
    have hz : Strip n (z 0) (z 1) := by
      simp only [z,Strip,Matrix.cons_val_zero,Matrix.cons_val_one]
      constructor
      · norm_num
      · constructor <;> linarith
    exact (strip_membership h hs hn hz).mp (hg.2 z)
  · intro hu
    refine ⟨stable h hs,fun z => ?_⟩
    obtain ⟨γ,hγ⟩ := forward_solves (locallyLipschitz h M e) hs z
    refine ⟨γ,hγ,?_⟩
    rcases dichotomy h hγ with hc|⟨n,hn,hne,_⟩
    · exact hc
    · exact (hne (hu n hn)).elim

omit h hs

def Shift (e n : ℕ) := Universal.U e (n-1)

theorem shifted_enumerable : Enumerable Shift := by
  have hu : REPred (fun p : ℕ × ℕ => Universal.U p.1 p.2) := Universal.enumerable
  have hp : Primrec (fun p : ℕ × ℕ => (p.1,p.2-1)) :=
    Primrec.fst.pair (Primrec.nat_sub.comp .snd (.const _))
  have hh := Partrec.comp hu hp.to_comp
  exact hh

open Index

theorem family :
    ∃ (H : Formula) (M : ℕ), BandScore Shift H ∧ (∀ e, SlowAnnuli (field M H e)) ∧
      Complete PiTwo (fun e => ODE.GAS (field M H e)) ∧
      ¬ ComputablePred (fun e => ODE.GAS (field M H e)) := by
  obtain ⟨H,h⟩ := bandScore shifted_enumerable
  obtain ⟨M,hM⟩ := field_slow h
  refine ⟨H,M,h,hM,?_⟩
  have he : (fun e => ODE.GAS (field M H e)) = Total := by
    funext e
    apply propext
    rw [gas_iff h (hM e)]
    exact ⟨fun he n => by simpa [Shift] using he (n+1) (by omega),fun he n _ => he (n-1)⟩
  rw [he]
  exact ⟨total_complete,total_undecidable⟩

end Plane.Escape
