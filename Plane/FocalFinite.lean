import Plane.FocalDegree
import Plane.ProbeEither

/-! # Nonuniform decisions at fixed degree via finite vanishing certificates -/
noncomputable section
namespace Plane.Focal.Exact
open Return.Rotation Search Euler Finset

variable (D : Exact) (o : Oracle)

def zeroCode := (D.rat 0).choose

theorem zero_spike (N i : ℕ) : D.spike N D.zeroCode i = 0 := by
  have hh : D.val D.zeroCode = 0 := (D.rat 0).choose_spec.trans Rat.cast_zero
  funext
  simp [spike,hh]

def Vanish (N e : ℕ) :=
  ∃ w u, D.Certificate o e (2*N) D.zeroCode w u

theorem vanish_re (N : ℕ) : REPred (D.Vanish o N) := by
  unfold Vanish
  apply enum_exists
  apply enum_exists
  exact D.certificate_re o (Primrec.snd.comp .fst) .snd (.const _) (.const _)
    (Primrec.fst.comp .fst)

variable {D o} {e : ℕ} {F : ℕ → Vector Unit} {f : ℂ → ℂ}

theorem Accurate.vanish_iff (h : D.Accurate o e F) (hJ : F 0 = J)
    (hf : Taylor F () f) {hr : Return.Rotation.Field f} (m : MapData hr)
    {p : Series} (hp : HasFPowerSeriesAt (fun r => m.P r - r) p 0) (N : ℕ) :
    D.Vanish o N e ↔ Prefix p (2*N+2) := by
  have hn : Even (2*N) := even_two_mul _
  constructor
  · rintro ⟨w,u,hu,hc⟩
    obtain ⟨V,c,hv,he⟩ := complete_prefix hJ h.field
      (V := D.candidate w) (N := 2*N) (fun i => D.row_form (i+2) _)
      (D.spike_mem _ _) (D.spike_odd hn D.zeroCode) (D.start w) (D.zero_spike _ _)
      (fun j hj => (h.check_iff hu w _ j (by omega) hn).mp (hc _ (by omega)))
    apply ((hv.tests hf m hp).prefix _).mp
    rintro (_|i) hi
    · rfl
    · rw [focal,he i (by omega),D.zero_spike]; rfl
  · intro hh
    obtain ⟨V,c,q⟩ := all_orders hJ h.field
    obtain ⟨w,hw⟩ := D.represents_prefix q.form q.base (2*N)
    choose g hg using h.available
    let u := List.ofFn (fun i : Fin (2*N+1) => g i)
    have hu (i : ℕ) (hi : i < 2*N+1) : o.gives e i (u.getD i ([],[])) := by
      rw [show u.getD i ([],[]) = g i by exact table_get g _ hi]
      exact hg i
    refine ⟨w,u,hu,fun j hj => (h.check_iff hu w _ j hj hn).mpr ?_⟩
    have he : D.spike (2*N) D.zeroCode j = c j := by
      rw [D.zero_spike]
      funext a
      exact (((q.tests hf m hp).prefix _).mpr hh (j+1) (by omega)).symm
    rw [he,← q.identity j]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [hw _ (by omega)]

/-- The bound is common to all names of fields of the specified degree.
The series and valid index set are used only in the correctness proof. -/
theorem fixed_degree (D : Exact) (o : Oracle) (d : ℕ)
    {G : ℕ → ℂ → ℂ} (h : ∀ e, Return.Rotation.Field (G e)) {S : ℕ → Prop}
    (ha : ∀ e, S e → ∃ p, HasFPowerSeriesAt (G e) p 0 ∧ FiniteDegree d p ∧
      D.Accurate o e (diagonal (fun _ => p))) :
    DecidesOn S (fun e => Center (flow (h e))) ∧
    DecidesOn S (fun e => ODE.LS (G e)) ∧ DecidesOn S (fun e => ODE.LAS (G e)) := by
  obtain ⟨N,hN⟩ := polynomial_cutoff d
  have hc (e : ℕ) (he : S e) :
      (D.Vanish o N e ↔ Center (flow (h e))) ∧
      (Center (flow (h e)) ↔ ODE.LS (G e) ∧ ¬ODE.LAS (G e)) := by
    obtain ⟨p,hp,hd,hF⟩ := ha e he
    obtain ⟨m⟩ := (h e).analytic_map
    obtain ⟨r,hr⟩ : AnalyticAt ℝ (fun x => m.P x - x) 0 := m.analytic.sub analyticAt_id
    have hj := linear_jet (g := fun _ : Unit => G e) (p := fun _ => p)
      (fun _ => hp) (fun _ => (h e).linear)
    have ht : Taylor (diagonal (fun _ : Unit => p)) () (G e) :=
      Taylor.of_series hp (h e).zero (fun _ _ => rfl)
    obtain ⟨_,c,q⟩ := all_orders hj hF.field
    refine ⟨(hF.vanish_iff hj ht m hr N).trans ⟨fun hu =>
      (hN _ p hp hd _ m r hr).mpr (fun i hi => hu i (by omega)),?_⟩,
      q.center_stability ht (h e)⟩
    intro hc
    have hz := (q.center ht (h e)).mp hc
    apply ((q.tests ht m hr).prefix _).mp
    rintro (_|i) _
    · rfl
    · exact hz i
  obtain ⟨P,Q,hP,hQ,he⟩ := D.uniform_series o (S := S) (f := G) (fun e _ => h e)
    (fun e he => by obtain ⟨p,hp,_,hw⟩ := ha e he; exact ⟨p,hp,hw⟩)
  have hv := D.vanish_re o N
  refine ⟨race hv (either hP hQ) ?_,race (either hv hP) hQ ?_,race hP (either hQ hv) ?_⟩
  all_goals
    intro e es
    obtain ⟨hv,hc'⟩ := hc e es
    obtain ⟨h₁,h₂⟩ := he e es
    have hu : ODE.LAS (G e) → ODE.LS (G e) := fun hs => hs.1
    simp only [hv,hc',h₁,h₂]
    tauto

end Plane.Focal.Exact
