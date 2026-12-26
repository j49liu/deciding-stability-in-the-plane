import Plane.Ratio

/-! # The first-jet stopping test and the analytic eigenvalue criterion -/

noncomputable section
namespace Plane.Foliate
open BlowupJet Euler.Net AlgebraicSeries Filter Topology
open Resolve (Expansion Jet)

variable {A : Jet} {F : Pt → Pt}

private theorem vertical (h : Expansion A F) (k : Fin 2) :
    (∀ i, A (0,i) k = 0) ↔ ∀ᶠ u in 𝓝 (0:ℝ), F ![0,u] k = 0 := by
  constructor
  · intro hz
    have hu : Tendsto (fun u : ℝ => (![0,u] : Pt)) (𝓝 0) (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro i
      fin_cases i
      · exact tendsto_const_nhds
      · exact tendsto_id
    filter_upwards [hu.eventually h] with u hsum
    apply ((proj k).hasSum hsum).unique
    apply hasSum_zero.congr_fun
    rintro ⟨i,j⟩
    by_cases hi : i = 0
    · simp [term,hi,proj,hz]
    · simp [term,zero_pow hi,proj]
  intro hz i
  have he : (fun u : ℝ => F ![0,u] k) =ᶠ[𝓝 0] fun _ => 0 := hz
  have hv := he.iteratedDeriv_eq i
  rw [h.axis_deriv,iteratedDeriv_const,ite_self] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by positivity)

theorem invX_iff (h : Expansion A F) : Inv A false ↔ Eigen.InvX F :=
  vertical h 0

theorem invY_iff (h : Expansion A F) : Inv A true ↔ Eigen.InvY F := by
  have ht : Tendsto (fun z : Pt => (![z 1,z 0] : Pt)) (𝓝 0) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact (continuous_apply 1).continuousAt
    · exact (continuous_apply 0).continuousAt
  have hs : Expansion (fun p => A (p.2,p.1)) (fun z => F ![z 1,z 0]) := by
    filter_upwards [ht.eventually h] with z hz
    apply ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hz).congr_fun
    rintro ⟨i,j⟩
    simp [term,mul_comm]
  exact vertical hs 1

private theorem diagonal_iff :
    Diagonal A ∧ ¬ Resonant A ↔ Eigen.Allowed (A (1,0) 0) (A (0,1) 1) := by
  rw [resonant_iff]
  constructor
  · rintro ⟨hd,hp⟩
    refine ⟨fun he => hp ?_,hp⟩
    have hn : A (0,1) 1 ≠ 0 := hd.elim (fun h => he ▸ h) id
    exact ⟨1,one_pos,by rw [he,div_self hn,Rat.cast_one]⟩
  · rintro ⟨hn,hp⟩
    refine ⟨?_,hp⟩
    by_cases h : A (1,0) 0 = 0
    · exact .inr fun he => hn (h.trans he.symm)
    exact .inl h

private theorem has_allowed (x y : ℝ) :
    Eigen.Has Eigen.Allowed (x+y) (x*y) ↔ Eigen.Allowed x y := by
  have ho {a b : ℝ} (h : Eigen.RealPair (x+y) (x*y) a b) :
      Eigen.Has Eigen.Allowed (x+y) (x*y) ↔ Eigen.Allowed a b := by
    constructor
    · rintro ⟨l,m,h',hp⟩
      obtain ⟨rfl,rfl⟩ := h.unique h'
      exact hp
    exact fun hp => ⟨_,_,h,hp⟩
  rcases le_total x y with h|h
  · exact ho ⟨h,rfl,rfl⟩
  exact (ho (a := y) (b := x) ⟨h,add_comm ..,mul_comm ..⟩).trans
    ⟨Eigen.Allowed.symm,Eigen.Allowed.symm⟩

theorem reduced_diagonal (h : Expansion A F) (hx : Inv A false) :
    Eigen.Reduced F ↔ Diagonal A ∧ ¬ Resonant A := by
  obtain ⟨r,C,hr,hm,hs⟩ := near_majorant h
  have ha := hm.expansion hr hs
  have hz : A (0,1) 0 = 0 := hx 1
  rw [Eigen.reduced_iff ha,Eigen.at_iff ha,Eigen.tr,Eigen.det,hz,zero_mul,sub_zero,
    has_allowed,diagonal_iff]

private theorem singular_terminal (hz : A (0,0) = 0) (b : Bool) :
    Terminal A b ↔ Inv A false ∧ (b = true → Inv A true) ∧ Diagonal A := by
  cases b
  · simp [Terminal,hz]
  · simp only [Terminal,ite_true,hz,ne_eq,not_true_eq_false,false_or,true_implies]
    exact ⟨And.right,fun h => ⟨.inl h.1,h⟩⟩

/-- For a convergent jet the purely coefficient-based predicate agrees
with the geometric branch and Jacobian test. -/
theorem adapted_iff (h : Expansion A F) (b : Bool) : Adapted A b ↔ Eigen.Adapted b F := by
  rw [Eigen.Adapted,Eigen.LocalTest,← invX_iff h,← invY_iff h,h.center,Adapted]
  by_cases hz : A (0,0) = 0
  · rw [singular_terminal hz]
    simp only [hz,true_implies,true_and,ne_eq,not_true_eq_false,false_and,or_false]
    constructor
    · rintro ⟨⟨hx,hy,hd⟩,hn⟩
      exact ⟨hx,hy,(reduced_diagonal h hx).mpr ⟨hd,hn⟩⟩
    rintro ⟨hx,hy,hr⟩
    obtain ⟨hd,hn⟩ := (reduced_diagonal h hx).mp hr
    exact ⟨⟨hx,hy,hd⟩,hn⟩
  have hn (h₀ : A (0,0) 0 = 0) (h₁ : A (0,0) 1 = 0) : False := by
    apply hz
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
  cases b
  · simp [Terminal,hz,or_comm]
  simp only [Terminal,ite_true,hz,ne_eq,not_false_eq_true,true_or,and_true,false_implies,
    false_and,false_or,true_and]
  exact ⟨fun he => he.imp (fun hx => ⟨hx,hn (hx 0)⟩) (fun hy => ⟨hy,fun hu => hn hu (hy 0)⟩),
    fun he => he.imp And.left And.left⟩

end Plane.Foliate
