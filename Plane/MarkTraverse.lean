import Plane.BranchTestRE

/-! # Testing a simple zero after division by a power of the first coordinate -/

noncomputable section
namespace Plane.Branch
open Chain Euler Euler.Net AlgebraicSeries Filter Topology
open Resolve (Expansion Jet)
open Isolates.Level (read)
open Focal.Exact (Known algebraicNames)

def Transverse (e : ℕ) (A : Poly) (a : ℕ) :=
  ∃ x y, graph (encode e A A a) 0 0 x ∧ graph (encode e A A a) 0 1 y ∧
    read x.2 = 0 ∧ read y.2 ≠ 0

private theorem transverse_aux {α : Type} [Primcodable α] {l : α → ℕ}
    {g : Isolates.Graph} (hg : Isolates.Enumerable g) (hl : Primrec l) :
    REPred (fun z => ∃ x y, g (l z) 0 0 x ∧ g (l z) 0 1 y ∧
      read x.2 = 0 ∧ read y.2 ≠ 0) := by
  unfold Isolates.Enumerable at hg
  apply enum_exists
  apply enum_exists
  have hp := Primrec.fst (α := α × Isolates.Coeff) (β := Isolates.Coeff)
  have he := hl.comp (Primrec.fst.comp hp)
  have hx := Primrec.snd.comp hp
  have hy := Primrec.snd (α := α × Isolates.Coeff) (β := Isolates.Coeff)
  apply both (Euler.pre hg (he.pair ((Primrec.const 0).pair ((Primrec.const 0).pair hx))))
  apply both (Euler.pre hg (he.pair ((Primrec.const 0).pair ((Primrec.const 1).pair hy))))
  exact both ((Known.code algebraicNames (Primrec.snd.comp hx)).eq_re (Known.zero _))
    ((Known.code algebraicNames (Primrec.snd.comp hy)).ne_re (Known.zero _))

theorem transverse_re {α : Type} [Primcodable α] {e a : α → ℕ} {A : α → Poly}
    (he : Primrec e) (hA : Primrec A) (ha : Primrec a) :
    REPred (fun z => Transverse (e z) (A z) (a z)) :=
  transverse_aux graph_re (encode_pr he hA hA ha)

variable {e a : ℕ} {A : Poly} {v : ℕ → Pt → ℝ} {P : Pt → ℝ}

theorem factor_data (h : Chain.System e v) (hP : AnalyticAt ℝ P 0)
    (hfac : ∀ᶠ z in 𝓝 (0:Pt), Chain.eval v A z = z 0 ^ a * P z) (B : Poly) :
    ∃ J, Coefficients graph (encode e A B a) J ∧ Expansion J (pair v B P) := by
  have hs : Chain.System (repack e A B) v := by
    refine ⟨h.analytic,fun i => ?_,fun i => ?_⟩
    · simp only [initial,row,repack_get]
      exact h.init i
    · simp only [row,repack_get]
      exact h.equation i
  have hp : AnalyticAt ℝ (pair v B P) 0 := by
    apply AnalyticAt.pi
    intro i
    fin_cases i
    · exact h.poly B
    · exact hP
  obtain ⟨J,hJ⟩ := BlowupLift.Taylor.of_analytic hp
  let F := pair v B (Chain.eval v A)
  have hv : Represents (repack e A B) F := by
    refine ⟨_,hs,Eventually.of_forall fun z k => ?_⟩
    fin_cases k <;> simp [field,F,pair,Chain.eval] <;> rfl
  have ht : Expansion (delay a J) F := by
    filter_upwards [hJ,hfac] with z hz he
    simpa only [F,pair,he,Matrix.cons_val_zero,Matrix.cons_val_one] using delay_sum hz a
  have hc := hv.samples ht
  exact ⟨J,delay_coeff (hc.coefficients hc.algebraic),hJ⟩

private theorem jacobian_iff {g : Isolates.Graph} {J : Jet} {l : ℕ}
    (hc : Coefficients g l J) :
    (∃ x y, g l 0 0 x ∧ g l 0 1 y ∧ read x.2 = 0 ∧ read y.2 ≠ 0) ↔
      J (0,0) 1 = 0 ∧ J (0,1) 1 ≠ 0 := by
  have he (i : ℕ) (x : Isolates.Coeff) (hx : g l 0 i x) :
      read x.2 = J (0,i) 1 := congrFun (hc.exactCoeff _ _ _ hx) 1
  constructor
  · rintro ⟨x,y,hx,hy,h₀,h₁⟩
    rw [← he _ _ hx, ← he _ _ hy]
    exact ⟨h₀,h₁⟩
  · intro h
    obtain ⟨x,hx⟩ := hc.get 0 0
    obtain ⟨y,hy⟩ := hc.get 0 1
    exact ⟨x,y,hx,hy,by rwa [he _ _ hx,he _ _ hy]⟩

theorem transverse_iff (h : Chain.System e v) (hP : AnalyticAt ℝ P 0)
    (hfac : ∀ᶠ z in 𝓝 (0:Pt), Chain.eval v A z = z 0 ^ a * P z) :
    Transverse e A a ↔ P 0 = 0 ∧ deriv (fun y => P ![0,y]) 0 ≠ 0 := by
  obtain ⟨J,hc,hJ⟩ := factor_data h hP hfac A
  have hz : P 0 = J (0,0) 1 := congrFun hJ.center 1
  have hd : deriv (fun y => P ![0,y]) 0 = J (0,1) 1 := by
    simpa [iteratedDeriv_one,pair] using hJ.axis_deriv 1 1
  rw [hz,hd]
  exact jacobian_iff hc

theorem implicit_curve (hP : AnalyticAt ℝ P 0) (hz : P 0 = 0)
    (hd : deriv (fun y => P ![0,y]) 0 ≠ 0) :
    ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧ ∀ᶠ x in 𝓝 (0:ℝ), P ![x,ψ x] = 0 := by
  let G (p : ℝ × ℝ) := P ![p.1,p.2]
  have ht : AnalyticAt ℝ (fun p : ℝ × ℝ => (![p.1,p.2] : Pt)) (0,0) := by
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact analyticAt_fst
    · exact analyticAt_snd
  have h0 : (![0,0] : Pt) = 0 := by funext i; fin_cases i <;> rfl
  have ha : AnalyticAt ℝ G (0,0) := hP.comp_of_eq ht h0
  have hG : G (0,0) = 0 := by simp only [G,h0,hz]
  have hu : AnalyticAt ℝ (fun y => G (0,y)) 0 :=
    ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨ψ,hψ,hψ₀,hsol⟩ := Plane.Hit.implicit_root ha hG
    hu.differentiableAt.hasDerivAt hd
  have hp : Tendsto (fun x => (x,ψ x)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds (by simpa [hψ₀] using hψ.continuousAt.tendsto)
  exact ⟨ψ,hψ,hψ₀,(hp.eventually hsol).mono fun _ hx => hx.mpr rfl⟩

theorem Transverse.chart (ht : Transverse e A a) (h : Chain.System e v)
    (hP : AnalyticAt ℝ P 0)
    (hfac : ∀ᶠ z in 𝓝 (0:Pt), Chain.eval v A z = z 0 ^ a * P z) :
    ∃ ψ, Chart e A a v P ψ := by
  obtain ⟨hz,hd⟩ := (transverse_iff h hP hfac).mp ht
  obtain ⟨ψ,hψ,h₀,hs⟩ := implicit_curve hP hz hd
  exact ⟨ψ,h,hP,hfac,hd,hψ,h₀,hs⟩

end Plane.Branch
