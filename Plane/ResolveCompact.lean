import Plane.ResolveEffective
import Plane.ResolveArms

/-!
# From the charts back to the plane

A neighborhood of the vertical direction leaves a compact interval
of finite slopes to cover. This gives a common neighborhood in the
plane even if all chart radii were chosen separately.
-/

noncomputable section
namespace Plane.Resolve
open Euler.Net AlgebraicSeries BlowupJet Filter Topology

variable {A : Jet} {F G : GermMap} {n m : ℕ} {b s : Bool} {c : ℝ}

theorem chart_tendsto (s : Bool) (c : ℝ) : Tendsto (chart s c) (𝓝 0) (𝓝 0) := by
  have he : chart s c 0 = 0 := by funext i; cases s <;> fin_cases i <;> simp [chart]
  have hc : Continuous (chart s c) := by
    apply continuous_pi
    intro i
    cases s <;> fin_cases i <;> simp [chart] <;> fun_prop
  simpa only [he] using hc.continuousAt.tendsto (x := (0:Pt))

theorem chart_ne_zero {z : Pt} (hx : z 0 ≠ 0) (s : Bool) (c : ℝ) :
    chart s c z ≠ 0 := by
  intro he
  apply hx
  cases s
  · exact congrFun he 0
  · exact congrFun he 1

/-- It suffices to test each finite slope and the vertical direction. -/
theorem eventually_charts {P : Pt → Prop} :
    (∀ᶠ z in 𝓝 (0:Pt), z ≠ 0 → P z) ↔
      ∀ s c, (s = true → c = 0) → ∀ᶠ z in 𝓝 (0:Pt), z 0 ≠ 0 → P (chart s c z) := by
  constructor
  · intro h s c _
    filter_upwards [(chart_tendsto s c).eventually h] with z hz hx
    exact hz (chart_ne_zero hx s c)
  intro h
  obtain ⟨r,hr,hv⟩ := Metric.eventually_nhds_iff.mp (h true 0 (fun _ => rfl))
  have hf : ∀ᶠ x in 𝓝 (0:ℝ), ∀ y ∈ Set.Icc (-(1/r)) (1/r), x ≠ 0 → P ![x,x*y] := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro c _
    have ht : Tendsto (fun p : ℝ × ℝ => (![p.1,p.2-c] : Pt)) (𝓝 (0,c)) (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro i
      fin_cases i
      · exact continuousAt_fst.tendsto
      · simpa using (continuousAt_snd.tendsto (x := ((0,c) : ℝ × ℝ))).sub_const c
    filter_upwards [ht.eventually (h false c (by simp))] with p hp hx
    simpa [chart] using hp hx
  have hy : ∀ᶠ z in 𝓝 (0:Pt), |z 1| < r :=
    (continuous_apply 1).abs.continuousAt.tendsto.eventually (gt_mem_nhds (by simpa))
  filter_upwards [hy,(continuous_apply 0).continuousAt.tendsto.eventually hf] with z hz h' hn
  by_cases hx : |z 0| < r * |z 1|
  · have hy : z 1 ≠ 0 := by
      intro hy
      simp [hy] at hx
      exact (abs_nonneg _).not_gt hx
    have hd : dist (![z 1,z 0/z 1] : Pt) 0 < r := by
      simp only [dist_zero_right,norm_point,max_lt_iff,Matrix.cons_val_zero,Matrix.cons_val_one,abs_div]
      exact ⟨hz,(div_lt_iff₀ (abs_pos.mpr hy)).mpr hx⟩
    have he : chart true 0 ![z 1,z 0/z 1] = z := by
      funext i
      fin_cases i <;> simp [chart,mul_div_cancel₀ _ hy]
    exact he ▸ hv hd hy
  · have he : r * |z 1| ≤ |z 0| := le_of_not_gt hx
    have hp : z 0 ≠ 0 := by
      intro h₀
      have h₁ : z 1 = 0 := by
        by_contra hh
        rw [h₀,abs_zero] at he
        exact (mul_pos hr (abs_pos.mpr hh)).not_ge he
      exact hn (by funext i; fin_cases i <;> assumption)
    have hd : z 1/z 0 ∈ Set.Icc (-(1/r)) (1/r) := by
      apply abs_le.mp
      rw [abs_div,div_le_div_iff₀ (abs_pos.mpr hp) hr,mul_comm,one_mul]
      exact he
    have hh : (![z 0,z 0*(z 1/z 0)] : Pt) = z := by
      funext i
      fin_cases i <;> simp [mul_div_cancel₀ _ hp]
    exact hh ▸ h' _ hd hp

theorem Tree.no_other_zero (h : Tree A F n) : ∀ᶠ z in 𝓝 (0:Pt), F z = 0 → z = 0 := by
  induction h with
  | leaf hf hu =>
    filter_upwards [hf.analytic.continuousAt.eventually_ne hu] with z hz he
    exact (hz he).elim
  | @split A F n m hf hz ho _ G ht _ ih =>
    suffices ∀ᶠ z in 𝓝 (0:Pt), z ≠ 0 → F z ≠ 0 by
      exact this.mono fun _ hh he => by_contra fun hn => hh hn he
    apply eventually_charts.mpr
    intro s c _
    filter_upwards [ht s c,ih s c] with z he hg hx
    rw [he]
    exact smul_ne_zero (pow_ne_zero _ hx) (fun hh => hx (congrFun (hg hh) 0))

theorem Tree.isolated (h : Tree A F n) (hz : F 0 = 0) : Isolates.Isolated F := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp h.no_other_zero
  exact ⟨hz,r,hr,fun _ hu => he (by simpa using hu)⟩

theorem isolated_iff_tree (hf : Expansion A F) (hz : F 0 = 0) :
    Isolates.Isolated F ↔ ∃ n, Tree A F n := by
  constructor
  · intro hi
    obtain ⟨n,h⟩ := principalize hf hi
    exact ⟨n+1,h⟩
  · rintro ⟨_,h⟩
    exact h.isolated hz

theorem effective_iff {g : Isolates.Graph} (hg : Isolates.Enumerable g) :
    ∃ R : ℕ → ℕ → Prop, Scalar.Enumerable R ∧
      ∀ {e A F}, Coefficients g e A → Expansion A F →
        (∀ n, R e n ↔ Tree A F n) ∧ (F 0 = 0 → (Isolates.Isolated F ↔ ∃ n, R e n)) := by
  obtain ⟨R,hR,he⟩ := effective hg
  refine ⟨R,hR,?_⟩
  intro e A F h hf
  obtain ⟨ht,hi⟩ := he h hf
  exact ⟨ht,fun hz => ⟨hi,fun ⟨n,hn⟩ => ((ht n).mp hn).isolated hz⟩⟩

/-- At the root there is no exceptional component. On subsequent
charts, x = 0 is exceptional and the flag records whether y = 0 is too. -/
def Off : Option Bool → Pt → Prop
  | none, z => z ≠ 0
  | some b, z => z 0 ≠ 0 ∧ (b = true → z 1 ≠ 0)

def incident : Option Bool → Bool → ℝ → Bool
  | none, _, _ => false
  | some b, s, c => corner b s c

def Avoids (a : Option Bool) (F : GermMap) : Prop :=
  ∀ᶠ z in 𝓝 (0:Pt), Off a z → F z ≠ 0

variable {a : Option Bool}

theorem avoids_root (hz : F 0 = 0) : Avoids none F ↔ Isolates.Isolated F := by
  constructor
  · intro h
    obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp h
    refine ⟨hz,r,hr,fun z hu he => ?_⟩
    exact by_contra fun hn => hs (by simpa using hu) hn he
  · rintro ⟨_,r,hr,hs⟩
    exact Metric.eventually_nhds_iff.mpr ⟨r,hr,fun z hu hn he =>
      hn (hs z (by simpa using hu) he)⟩

theorem off_chart (a : Option Bool) (hc : s = true → c = 0) :
    ∀ᶠ z in 𝓝 (0:Pt), Off a (chart s c z) ↔ Off (some (incident a s c)) z := by
  cases a with
  | none =>
    apply Eventually.of_forall
    intro z
    simp only [Off,incident,Bool.false_eq_true,IsEmpty.forall_iff,and_true]
    refine ⟨fun hn hx => hn ?_,fun hx => chart_ne_zero hx s c⟩
    funext i
    cases s <;> fin_cases i <;> simp [chart,hx]
  | some b =>
    cases s with
    | true =>
      specialize hc rfl
      subst c
      apply Eventually.of_forall
      intro z
      cases b <;> simp [Off,incident,chart,corner]
      tauto
    | false =>
      by_cases hn : c = 0
      · subst c
        apply Eventually.of_forall
        intro z
        cases b <;> simp [Off,incident,chart,corner]
      have he : ∀ᶠ z in 𝓝 (0:Pt), z 1 + c ≠ 0 :=
        ((continuous_apply 1).add continuous_const).continuousAt.eventually_ne (by simpa)
      filter_upwards [he] with z hz
      cases b <;> simp [Off,incident,chart,corner,hn,hz]

theorem Avoids.step (h : Avoids a F) (hc : s = true → c = 0)
    (ht : ∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = z 0 ^ m • G z) :
    Avoids (some (incident a s c)) G := by
  filter_upwards [ht,off_chart a hc,(chart_tendsto s c).eventually h] with z he ho hh hu hz
  exact hh (ho.mpr hu) (by rw [he,hz,smul_zero])

theorem avoids_of_charts (h : ∀ s c, (s = true → c = 0) → ∃ G : GermMap,
    (∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = z 0 ^ m • G z) ∧
    Avoids (some (incident a s c)) G) : Avoids a F := by
  suffices ∀ᶠ z in 𝓝 (0:Pt), z ≠ 0 → Off a z → F z ≠ 0 by
    filter_upwards [this] with z he ho
    apply he _ ho
    cases a with
    | none => exact ho
    | some _ => exact fun hz => ho.1 (congrFun hz 0)
  apply eventually_charts.mpr
  intro s c hc
  obtain ⟨G,ht,hg⟩ := h s c hc
  filter_upwards [ht,hg,off_chart a hc] with z he hh hu hx ho
  rw [he]
  exact smul_ne_zero (pow_ne_zero m hx) (hh (hu.mp ho))

theorem Mark.detects {ψ : ℝ → ℝ} (hm : Mark A F m ψ) (hf : Expansion A F) :
    ¬ Avoids (some false) F := by
  intro h
  have he : ∀ᶠ x in 𝓝 (0:ℝ), x = 0 := by
    filter_upwards [(graph_near hm.analytic hm.zero).eventually (h.and (hm.graph hf))]
      with x hx
    by_contra hn
    exact hx.1 ⟨hn,by simp⟩ (hx.2.mpr rfl)
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨x,hx,hxr⟩ := exists_between hr
  exact hx.ne' (hs (by simpa [abs_of_pos hx]))

/-- A finite witness of a marked terminal graph. The height includes
all blow-ups, including the first blow-up at the origin. -/
inductive MarkedPath : ℕ → Jet → GermMap → Option Bool → Prop where
  | tip {n : ℕ} {A : Jet} {F : GermMap} {m : ℕ} {ψ : ℝ → ℝ} (hm : Mark A F m ψ) : MarkedPath n A F (some false)
  | step {n : ℕ} {A : Jet} {F : GermMap} {m : ℕ} {a : Option Bool} {s : Bool} {c : ℝ}
      {G : GermMap} (hz : F 0 = 0) (ho : Order A m) (hc : s = true → c = 0)
      (hg : Expansion (child A m s c) G)
      (ht : ∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = z 0 ^ m • G z)
      (path : MarkedPath n (child A m s c) G (some (incident a s c))) :
      MarkedPath (n+1) A F a

theorem MarkedPath.detects (h : MarkedPath n A F a) (hf : Expansion A F) : ¬ Avoids a F := by
  induction h with
  | tip hm => exact hm.detects hf
  | step _ _ hc hg ht _ ih => exact fun hh => ih hg (hh.step hc ht)

theorem Stop.path (h : Stop A F b) (hf : Expansion A F) (hn : ¬ Avoids (some b) F) (n : ℕ) :
    MarkedPath n A F (some b) := by
  rcases h with hu|⟨rfl,m,ψ,hm⟩
  · exact (hn ((hf.analytic.continuousAt.eventually_ne hu).mono fun _ h _ => h)).elim
  · exact .tip hm

theorem Level.path (h : Level n A F b) (hf : Expansion A F) :
    MarkedPath n A F (some b) ↔ ¬ Avoids (some b) F := by
  refine ⟨fun hp => hp.detects hf,?_⟩
  intro hn
  induction n generalizing A F b with
  | zero => exact Stop.path h hf hn _
  | succ n ih =>
    rw [Level] at h
    rcases h with hs|⟨hz,m,ho,hs⟩
    · exact hs.path hf hn _
    by_contra hp
    apply hn
    apply avoids_of_charts (m := m)
    intro s c hc
    obtain ⟨G,hg,ht,hl⟩ := hs s c hc
    refine ⟨G,ht,?_⟩
    by_contra hng
    exact hp (.step hz ho hc hg ht (ih hl hg hng))

/-- The height is common to all directions. A marked path exists
at this height exactly when zeros accumulate at the origin. -/
theorem resolve_detect (hf : Expansion A F) (hz : F 0 = 0) (hne : A ≠ 0) :
    ∃ m n, Order A m ∧
      (∀ s c, (s = true → c = 0) → ∃ G : GermMap,
        Expansion (child A m s c) G ∧
        (∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = z 0 ^ m • G z) ∧
        Level n (child A m s c) G false) ∧
      (MarkedPath (n+1) A F none ↔ ¬ Isolates.Isolated F) := by
  obtain ⟨m,n,ho,hs⟩ := resolve hf hne
  refine ⟨m,n,ho,hs,?_⟩
  rw [← avoids_root hz]
  refine ⟨fun hp => hp.detects hf,?_⟩
  intro hn
  by_contra hp
  apply hn
  apply avoids_of_charts (m := m)
  intro s c hc
  obtain ⟨G,hg,ht,hl⟩ := hs s c hc
  refine ⟨G,ht,?_⟩
  by_contra hng
  exact hp (.step hz ho hc hg ht ((hl.path hg).mpr hng))

end Plane.Resolve
