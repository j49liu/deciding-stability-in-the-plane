import Plane.MarkDecision
import Plane.ProjectPolynomialGerm

/-!
# Asymptotic stability on finite chain data

An isolation decision makes the monodromic branch decidable. Every
other branch admits a decision for local asymptotic stability, including
a curve of equilibria. A limit prediction needs only the positive
isolation search.
-/
noncomputable section
namespace Plane.Chain
open AlgebraicSeries Search Euler.Net Filter Topology

variable {D P Q : ℕ → Prop} {V : ℕ → ℂ → ℂ}

private theorem by_decision (hp : DecidesOn D P)
    (hy : DecidesOn (fun e => D e ∧ P e) Q)
    (hn : DecidesOn (fun e => D e ∧ ¬ P e) Q) : DecidesOn D Q := by
  obtain ⟨s,hs,hs'⟩ := hp
  obtain ⟨y,hy,hy'⟩ := hy
  obtain ⟨n,hn,hn'⟩ := hn
  have hc : ComputablePred (fun z : ℕ × ℕ => z.2 = 1) :=
    (Primrec.eq.comp .snd (.const 1)).computablePred
  have ht := (Partrec.cond hc.decide (hy.comp .fst) (hn.comp .fst)).to₂
  refine ⟨_,hs.bind ht,fun e he => Part.mem_bind_iff.mpr ⟨_,hs' e he,?_⟩⟩
  by_cases h : P e
  · simpa [Rates.bit,h] using hy' e ⟨he,h⟩
  · simpa [Rates.bit,h] using hn' e ⟨he,h⟩

private theorem negative (h : ∀ e, D e → ¬P e) : DecidesOn D P := by
  exact ⟨_,(Computable.const (0:ℕ)).partrec,fun e he => by simp [Rates.bit,h e he]⟩

private theorem restrict_decision {D' : ℕ → Prop} (h : DecidesOn D P)
    (hd : ∀ e, D' e → D e) : DecidesOn D' P := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,hs,fun e h => he e (hd e h)⟩

theorem monodromy (h : ∀ e, D e → Input e (V e)) :
    DecidesOn D (fun e => Monodromic (V e)) := by
  apply by_decision (Chain.isolation h)
  · obtain ⟨ho,hc⟩ := characteristics (D := fun e => D e ∧ Cycle.Isolated (V e))
      (fun e he => h e he.1) (fun _ he => he.2)
    apply by_decision hc
    · exact negative fun _ hd hm => hm.2.1 hd.2
    apply Foliate.complement_on (restrict_decision ho (fun _ he => he.1))
    exact fun _ he => ⟨fun hm => hm.2.2,fun hn => ⟨he.1.2,he.2,hn⟩⟩
  · exact negative fun _ he hm => he.2 hm.1

theorem las_off_monodromy (h : ∀ e, D e → Input e (V e))
    (hm : ∀ e, D e → ¬Monodromic (V e)) : DecidesOn D (fun e => ODE.LAS (V e)) := by
  apply by_decision (Chain.isolation h)
  · exact (off_monodromy (fun e he => h e he.1) (fun _ he => he.2)
      (fun e he => hm e he.1)).2
  · apply negative
    intro e he
    obtain ⟨_,hA⟩ := compile h e he.1
    exact hA.cases.1 he.2

theorem las_decision_iff (h : ∀ e, D e → Input e (V e)) :
    DecidesOn D (fun e => ODE.LAS (V e)) ↔
      DecidesOn (fun e => D e ∧ Monodromic (V e)) (fun e => ODE.LAS (V e)) := by
  refine ⟨fun h => restrict_decision h (fun _ he => he.1),fun hm => ?_⟩
  apply by_decision (monodromy h) hm
  exact las_off_monodromy (fun e he => h e he.1)
    (fun _ he => he.2)

private theorem las_of_isolated (h : ∀ e, D e → Input e (V e))
    (hp : Guess.Predictions (fun e => D e ∧ Cycle.Isolated (V e)) V) :
    Guess.Test D (fun e => ODE.LAS (V e)) := by
  obtain ⟨t,ht,ht'⟩ := Guess.test_of_re (Guess.isolation graph_re (compile h))
  obtain ⟨g,hg,hg'⟩ := hp
  refine ⟨fun e n => if t e n = true then (g e n).2 else false,
    Primrec.ite (Primrec.eq.comp ht (.const true)) (Primrec.snd.comp hg) (.const false),
    fun e he => ?_⟩
  by_cases hi : Cycle.Isolated (V e)
  · filter_upwards [ht' e he,hg' e ⟨he,hi⟩] with n hn hh
    rw [ite_eq_left (hn.mpr hi)]
    exact hh.2
  obtain ⟨_,hA⟩ := compile h e he
  filter_upwards [ht' e he] with n hn
  simp [mt hn.mp hi,hA.cases.1 hi]

theorem las_prediction (h : ∀ e, D e → Input e (V e)) (hn : Nonaccumulation) :
    Guess.Test D (fun e => ODE.LAS (V e)) :=
  las_of_isolated h (Guess.isolated_predictions graph_re
    (fun e he => compile h e he.1) (fun _ he => he.2) hn)

theorem polynomial_las_prediction (h : ∀ e, D e → Input e (V e))
    (hp : ∀ e, D e → Guess.PolynomialAtZero (V e)) (u : Hilbert16.ODE.Uniform) :
    Guess.Test D (fun e => ODE.LAS (V e)) :=
  las_of_isolated h (Guess.polynomial_isolated u graph_re
    (fun e he => compile h e he.1) (fun _ he => he.2) (fun e he => hp e he.1))


open Escape (coords)
open scoped ContDiff

variable {e : ℕ} {X Y : ℂ → ℂ}

theorem Input.congr (h : Input e X) (he : Y =ᶠ[𝓝 0] X) : Input e Y := by
  obtain ⟨⟨v,hv,ht⟩,hz⟩ := h
  refine ⟨⟨v,hv,?_⟩,he.self_of_nhds.trans hz⟩
  have hs : Tendsto coords.symm (𝓝 0) (𝓝 0) := by
    simpa using (coords.symm.continuousAt (x := 0)).tendsto
  filter_upwards [hs.eventually he,ht] with z he' hz'
  simpa only [pointField,he'] using hz'

/-- The same chain code always permits a smooth, globally Lipschitz
extension with compact support. This preserves LAS and precludes GAS. -/
theorem Input.compact_extension (h : Input e X) :
    ∃ Y : ℂ → ℂ, Input e Y ∧ Y =ᶠ[𝓝 0] X ∧ ContDiff ℝ ∞ Y ∧
      HasCompactSupport Y ∧ (∃ L, LipschitzWith L Y) ∧
      (ODE.LAS Y ↔ ODE.LAS X) ∧ ¬ ODE.GAS Y := by
  have ha : AnalyticAt ℝ X 0 := by
    have ht : AnalyticAt ℝ (pointField X) (coords 0) := by
      rw [map_zero]
      exact h.1.analytic
    simpa [pointField,Function.comp_def] using
      ((coords.symm.analyticAt _).comp (ht.comp (coords.analyticAt (0:ℂ))))
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  let χ : ContDiffBump (0:ℂ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let q := (χ : ℂ → ℝ) • (id : ℂ → ℂ)
  let Y := X ∘ q
  have hq : ContDiff ℝ ∞ q := χ.contDiff.smul contDiff_id
  have hout (z : ℂ) (hz : r ≤ ‖z‖) : q z = 0 := by
    have he := χ.zero_of_le_dist (x := z) (by rw [dist_zero_right]; exact hz)
    simp [q,he]
  have hin (z : ℂ) (hz : ‖z‖ < r/2) : Y z = X z := by
    have he := χ.one_of_mem_closedBall (x := z) (mem_closedBall_zero_iff.mpr hz.le)
    simp [Y,q,he]
  have he : Y =ᶠ[𝓝 0] X := Metric.eventually_nhds_iff.mpr
    ⟨r/2,half_pos hr,fun z hz => hin z (by simpa using hz)⟩
  have hy : ContDiff ℝ ∞ Y := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    have hs : dist (q z) 0 < r := by
      rw [dist_zero_right]
      rcases lt_or_ge ‖z‖ r with hz|hz
      · change ‖χ z • z‖ < r
        rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
        exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt hz
      · rwa [hout z hz,norm_zero]
    exact (hu hs).contDiffAt.comp z hq.contDiffAt
  have hc : HasCompactSupport Y := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) r)
    intro z hz
    by_contra hn
    rw [mem_closedBall_zero_iff] at hn
    exact hz (by simp [Y,hout z (le_of_not_ge hn),h.2])
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hy (by simp)
  refine ⟨Y,h.congr he,he,hy,hc,⟨L,hL⟩,(stability hL.locallyLipschitz (half_pos hr) hin).2,?_⟩
  intro hg
  have hz : Y (r:ℂ) = 0 := by
    rw [show Y (r:ℂ) = X (q (r:ℂ)) from rfl,hout _ (by simp [abs_of_pos hr]),h.2]
  have hs : ODE.Solves Y (r:ℂ) (fun _ => (r:ℂ)) :=
    ⟨rfl,fun t _ => by simpa [hz] using hasDerivWithinAt_const t (Set.Ici 0) (r:ℂ)⟩
  obtain ⟨γ,hγ,ht⟩ := hg.2 (r:ℂ)
  have hn : Tendsto (fun _ : ℝ => (r:ℂ)) atTop (𝓝 0) :=
    ht.congr' ((eventually_ge_atTop _).mono fun _ h' => hγ.unique hs hL.locallyLipschitz h')
  exact hr.ne' (by exact_mod_cast tendsto_nhds_unique tendsto_const_nhds hn)


private theorem sink_of_rows {k n : ℕ} {v : ℕ → Pt → ℝ} (h : System k v)
    (hx : ∀ z : Pt, v 0 z = z 0) (hy : ∀ z : Pt, v 1 z = z 1)
    (hn : ∀ z : Pt, v n z = -1) : ∃ e, Input e (fun z => -z) := by
  let e := Branch.repack k [[1,n]] [[0,n]]
  have hs : System e v := by
    refine ⟨h.analytic,fun i => ?_,fun i => ?_⟩
    · simp only [initial,row,e,Branch.repack_get]
      exact h.init i
    · simp only [row,e,Branch.repack_get]
      exact h.equation i
  refine ⟨e,⟨v,hs,Eventually.of_forall fun z i => ?_⟩,neg_zero⟩
  fin_cases i <;> simp [e,field,word,value,hx,hy,hn,pointField]

private theorem sink_code : ∃ e, Input e (fun z => -z) := by
  let k := Encodable.encode (([],[],[]) : Data)
  let v (i : ℕ) (_ : Pt) := Isolates.Level.read i
  have hr (i : ℕ) : row k i = (i,[],[]) := by
    simp [k,row,get,List.getD_eq_getElem?_getD]
  have hv : System k v := by
    refine ⟨fun _ => analyticAt_const,fun i => by rw [initial,hr],fun i => ?_⟩
    filter_upwards with z
    intro w
    simp [v,hr,value]
  obtain ⟨n,hn⟩ := Focal.Exact.algebraicNames.rat (-1)
  have hneg : Isolates.Level.read n = -1 := by simpa [Isolates.Level.read] using hn
  exact sink_of_rows (n := n+2) (hv.pull false 0) (fun _ => rfl) (fun _ => rfl)
    (fun _ => hneg)

private theorem sink_lip : LipschitzWith 1 (fun x : ℂ => -x) :=
  LipschitzWith.of_dist_le_mul fun x y => by simp

private theorem sink_gas : ODE.GAS (fun z : ℂ => -z) := by
  let γ (z : ℂ) (t : ℝ) := Real.exp (-t) • z
  have hs (z : ℂ) : ODE.Solves (fun x => -x) z (γ z) := by
    refine ⟨by simp [γ],fun t _ => ?_⟩
    simpa [γ] using ((hasDerivAt_id' t).neg.exp.smul_const z).hasDerivWithinAt
      (s := Set.Ici 0)
  have hl : LocallyLipschitz (fun x : ℂ => -x) := sink_lip.locallyLipschitz
  constructor
  · intro ε hε
    refine ⟨ε,hε,fun z hz => ⟨⟨γ z,hs z⟩,fun η hη t ht => ?_⟩⟩
    rw [hη.unique (hs z) hl ht]
    unfold γ
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))).trans_lt hz
  · intro z
    refine ⟨γ z,hs z,?_⟩
    simpa only [Function.comp_def,zero_smul] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).smul_const z

/-- Even an arbitrary stage sequence cannot predict GAS from a germ
code for all smooth Lipschitz realizations with LAS. -/
theorem gas_no_predictor :
    ¬ ∃ g : ℕ → ℕ → Bool, ∀ e X, Input e X → ContDiff ℝ ∞ X →
      (∃ L, LipschitzWith L X) → ODE.LAS X →
      ∀ᶠ n in atTop, g e n = true ↔ ODE.GAS X := by
  rintro ⟨g,hg⟩
  obtain ⟨e,h⟩ := sink_code
  obtain ⟨Y,hY,_,hs,_,hl,ha,hn⟩ := h.compact_extension
  have hx : ODE.LAS (fun z : ℂ => -z) :=
    ⟨sink_gas.1,1,one_pos,fun z _ => sink_gas.2 z⟩
  have h₁ := hg e _ h (contDiff_id.neg) ⟨_,sink_lip⟩ hx
  have h₂ := hg e _ hY hs hl (ha.mpr hx)
  obtain ⟨n,h₁,h₂⟩ := (h₁.and h₂).exists
  exact hn (h₂.mp (h₁.mpr sink_gas))

end Plane.Chain
