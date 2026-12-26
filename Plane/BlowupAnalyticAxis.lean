import Plane.BlowupAnalyticSlope

/-!
# Singularities and contacts on the new exceptional branch

If the field has order d, the adjugate has exceptional order d or d+1.
The first case makes the exceptional branch invariant. In the second,
the normal component is a nonzero polynomial on the branch.
-/

noncomputable section
namespace Plane.BlowupJet
open Euler.Net AlgebraicSeries Finset Polynomial Filter Topology
variable {A : Index → Pt} {d m : ℕ} {s : Bool} {c : ℝ} {G : Pt → Pt}

theorem axis_value {v : ℝ}
    (h : HasSum (term (divide m (numerator s c A)) ![0,v]) (G ![0,v])) (k : Fin 2) :
    G ![0,v] k = (exceptional s c A m k).eval v := by
  let f := term (divide m (numerator s c A)) ![0,v]
  let j (i : ℕ) : Index := (0,i)
  have hj : Function.Injective j := fun a b he => congrArg Prod.snd he
  have hz : ∀ p ∉ (range (m+2)).image j, f p = 0 := by
    rintro ⟨i,l⟩ hh
    by_cases hi : i = 0
    · subst i
      have hl : m+1 < l := by
        by_contra! h'
        exact hh (mem_image.mpr ⟨l,mem_range.mpr (by omega),rfl⟩)
      simp [f,term,divide,numerator_degree hl]
    · simp [f,term,zero_pow hi]
  have he : G ![0,v] = ∑ p ∈ (range (m+2)).image j, f p := h.unique
    (hasSum_sum_of_ne_finset_zero hz)
  rw [he,sum_image hj.injOn,Finset.sum_apply,exceptional,eval_finsetSum]
  exact sum_congr rfl fun i _ => by simp [f,j,term,divide,mul_comm]

theorem axis_near
    (h : ∀ᶠ z in 𝓝 (0:Pt), HasSum (term (divide m (numerator s c A)) z) (G z)) :
    ∀ᶠ v in 𝓝 (0:ℝ), G ![0,v] = numerator s (v+c) A (m,0) := by
  have hc : Tendsto (fun v : ℝ => (![0,v] : Pt)) (𝓝 0) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro k
    fin_cases k
    · exact tendsto_const_nhds
    · exact tendsto_id
  filter_upwards [hc.eventually h] with v hv
  exact funext fun k => (axis_value hv k).trans (exceptional_eval _ _ _ _ _ _)

theorem exceptional_identical (s : Bool) (c : ℝ) (A : Index → Pt) (m : ℕ) (k : Fin 2) :
    exceptional s c A m k = 0 ↔ ∀ t : ℝ, numerator s t A (m,0) k = 0 := by
  constructor
  · intro h t
    have he := exceptional_eval s c A m k (t-c)
    simpa [h] using he.symm
  intro h
  apply Polynomial.funext
  intro t
  rw [exceptional_eval,h,eval_zero]

theorem exceptional_roots {k : Fin 2} (h : exceptional s c A m k ≠ 0)
    {U : Set ℝ} (hU : ∀ t ∈ U, numerator s t A (m,0) k = 0) :
    U.Finite ∧ U.ncard ≤ m+1 := by
  classical
  let p := exceptional s c A m k
  have hm : Set.MapsTo (fun t => t-c) U (↑p.roots.toFinset : Set ℝ) := by
    intro t ht
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots h,IsRoot,exceptional_eval,
      sub_add_cancel,hU t ht]
  have hi : Set.InjOn (fun t => t-c) U :=
    fun _ _ _ _ he => sub_left_inj.mp he
  have hf := p.roots.toFinset.finite_toSet
  refine ⟨Set.Finite.of_injOn hm hi hf,?_⟩
  apply (Set.ncard_le_ncard_of_injOn _ hm hi hf).trans
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' p).trans (exceptional_degree ..))

theorem Leading.singular_slopes (h : Leading m (numerator s c A)) :
    {t : ℝ | numerator s t A (m,0) = 0}.Finite ∧
      {t : ℝ | numerator s t A (m,0) = 0}.ncard ≤ m+1 := by
  obtain ⟨k,hk⟩ := h.some_exceptional
  exact exceptional_roots hk (fun _ ht => congrFun ht k)

theorem Leading.adj_order (h : Leading m (numerator s c A)) (ho : Resolve.Order A d) :
    m = d ∨ m = d+1 := by
  obtain ⟨p,hp,ha⟩ := ho.hit
  have hb := order_bound (a := true) (s := s) (c := c) h ha
  obtain ⟨j,hj⟩ := h.2
  have hm : d ≤ m := le_of_not_gt (fun he => hj (ho.low.numerator_divisible m j he))
  omega

theorem Leading.transverse (h : Leading m (numerator s c A)) (ho : Resolve.Order A d) :
    exceptional s c A m 0 = 0 ↔ m = d := by
  constructor
  · intro hzero
    rcases h.adj_order ho with he|he
    · exact he
    subst m
    obtain ⟨j,hj⟩ := (ho.leading s c).2
    have hf (i : ℕ) : pull s c A (d,i) (first s) = 0 := by
      have hx := exceptional_coeff s c A (d+1) 0 i
      simpa [hzero,numerator,sign_ne] using hx.symm
    have hs : pull s c A (d,j) (second s) = 0 := by
      have hx := congrFun (h.1 d j (by omega)) 1
      simpa [numerator,hf,sign_ne] using hx
    apply (hj ?_).elim
    funext k
    cases s <;> fin_cases k <;> first | exact hf _ | exact hs
  rintro rfl
  apply (exceptional_zero _ _ _ _ _).mpr
  intro j _
  by_cases hm : m = 0
  · simp [numerator,hm]
  have he : pull s c A (m-1,j) = 0 := ho.low.pull_divisible _ _ (by omega)
  simp [numerator,hm,he]

theorem Leading.branch (h : Leading m (numerator s c A)) (ho : Resolve.Order A d) :
    (m = d ∧ ∀ t : ℝ, numerator s t A (m,0) 0 = 0) ∨
    (m = d+1 ∧ {t : ℝ | numerator s t A (m,0) 0 = 0}.Finite ∧
      {t : ℝ | numerator s t A (m,0) 0 = 0}.ncard ≤ m+1) := by
  rcases h.adj_order ho with he|he
  · exact .inl ⟨he,(exceptional_identical ..).mp ((h.transverse ho).mpr he)⟩
  have ht : exceptional s c A m 0 ≠ 0 := (h.transverse ho).not.mpr (by omega)
  exact .inr ⟨he,exceptional_roots ht (fun _ ht => ht)⟩

end Plane.BlowupJet
