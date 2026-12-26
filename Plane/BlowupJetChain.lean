import Plane.BlowupJetUniversal
import Plane.BlowupAnalytic

/-!
# Iterating analytic coefficient programs with maximal exceptional division

The graph remains in the same numbering at every node. We expose the
division order by a separate graph. Knowing the order is useful for
determining the direction of time on each side of the new divisor.
-/
noncomputable section
namespace Plane.BlowupJet
open Euler.Net AlgebraicSeries Focal.Exact Filter Topology

abbrev JetData := Index → Pt
abbrev LocalMap := Pt → Pt

def Represents (e : ℕ) (A : JetData) (F : LocalMap) :=
  Coefficients machine e A ∧ A ≠ 0 ∧ ∀ᶠ z in 𝓝 (0:Pt), HasSum (term A z) (F z)

def stepField (p : Step) := transform p.1 p.2.1 (algebraicNames.val p.2.2)

inductive Chain (A : JetData) (F : LocalMap) : List Step → JetData → LocalMap → Prop
  | nil : Chain A F [] A F
  | cons {l B G m H} (p : Step) (prev : Chain A F l B G)
      (leading : Leading m (stepRaw p B))
      (sum : ∀ᶠ z in 𝓝 (0:Pt), HasSum (term (divide m (stepRaw p B)) z) (H z))
      (eq : ∀ᶠ z in 𝓝 (0:Pt), stepField p G z = (z 0^m) • H z) :
      Chain A F (p::l) (divide m (stepRaw p B)) H

variable {A B : JetData} {F G : LocalMap} {e m : ℕ} {p : Step} {l : List Step}

theorem Represents.exists_order (h : Represents e A F) (p : Step) :
    ∃! m, OrderAt e p m := by
  obtain ⟨m,hm⟩ := leading_exists (raw_ne_zero (a := p.1) (s := p.2.1)
    (c := algebraicNames.val p.2.2) h.2.1)
  exact ⟨m,(orderAt_iff h.1 p m).mpr hm,
    fun n hn => ((orderAt_iff h.1 p n).mp hn).unique hm⟩

theorem Represents.next (h : Represents e A F) (hl : OrderAt e p m) :
    ∃ G, Represents (BlowupJet.next e p) (divide m (stepRaw p A)) G ∧
      ∀ᶠ z in 𝓝 (0:Pt), stepField p F z = (z 0^m) • G z := by
  have hm := (orderAt_iff h.1 p m).mp hl
  obtain ⟨G,_,hs,he⟩ := divided_transform p.1 p.2.1 (algebraicNames.val p.2.2) h.2.2 hm.1
  refine ⟨G,⟨next_coeff h.1 hm,?_,hs⟩,he⟩
  obtain ⟨j,hj⟩ := hm.divide
  exact fun hz => hj (congrFun hz (0,j))

theorem Represents.chain (h : Represents e A F) (l : List Step) :
    ∃ B G, Chain A F l B G ∧ Represents (run e l) B G := by
  induction l with
  | nil => exact ⟨A,F,.nil,h⟩
  | cons p l ih =>
    obtain ⟨B,G,hc,hr⟩ := ih
    obtain ⟨m,hm,_⟩ := hr.exists_order p
    obtain ⟨H,hh,he⟩ := hr.next hm
    exact ⟨_,H,.cons p hc ((orderAt_iff hr.1 p m).mp hm) hh.2.2 he,hh⟩

theorem Chain.represents (hc : Chain A F l B G) (h : Represents e A F) :
    Represents (run e l) B G := by
  induction hc with
  | nil => exact h
  | cons p _ hm hs _ ih =>
    obtain ⟨j,hj⟩ := hm.divide
    exact ⟨next_coeff ih.1 hm,fun hz => hj (congrFun hz _),hs⟩

theorem Chain.unique (hc : Chain A F l B G) (h : Represents e A F)
    {B' : JetData} {G' : LocalMap} (hc' : Chain A F l B' G') :
    B = B' ∧ G =ᶠ[𝓝 0] G' := by
  obtain ⟨hb,_,hs⟩ := hc.represents h
  obtain ⟨hb',_,hs'⟩ := hc'.represents h
  have he : B = B' := by
    funext ⟨i,j⟩
    obtain ⟨y,hy⟩ := hb.get i j
    exact (hb.exactCoeff _ _ _ hy).symm.trans (hb'.exactCoeff _ _ _ hy)
  subst B'
  exact ⟨rfl,(hs.and hs').mono fun _ hz => hz.1.unique hz.2⟩

/-- The same primitive recursive index transformation works for arbitrary
lengths, centers and chart choices. -/
theorem iterated {g : Isolates.Graph} (hg : Isolates.Enumerable g) :
    ∃ change : ℕ → List Step → ℕ, Primrec₂ change ∧
      ∀ {e A F}, Coefficients g e A → A ≠ 0 →
        (∀ᶠ z in 𝓝 (0:Pt), HasSum (term A z) (F z)) → ∀ l,
          ∃ B G, Chain A F l B G ∧ Represents (change e l) B G ∧
            HasFPowerSeriesAt G (series B) 0 := by
  refine ⟨fun e l => run (compile hg e) l,
    run_pr.comp₂ ((compile_pr hg).comp₂ Primrec₂.left) Primrec₂.right,?_⟩
  intro e A F h hn hs l
  have hr : Represents (compile hg e) A F := ⟨(recode hg).mpr h,hn,hs⟩
  obtain ⟨B,G,hc,hb⟩ := hr.chain l
  exact ⟨B,G,hc,hb,(expansion hb.2.2).1⟩

/-- The second flag is true on the side u < 0. -/
def orientation (s neg : Bool) (m : ℕ) : ℝ :=
  sign s * sign neg ^ (m+1)

theorem orientation_pos {s b : Bool} {c : ℝ} {z : Pt} (hz : 0 < sign b * z 0) (m : ℕ) :
    0 < orientation s b m * ((jac s c z).det / z 0^m) := by
  have h0 : z 0 ≠ 0 := right_ne_zero_of_mul hz.ne'
  rw [orientation,jac_det]
  apply (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero (pow_ne_zero m h0))).mp
  convert! mul_pos (sq_pos_of_ne_zero (sign_ne s)) (pow_pos hz (m+1)) using 1
  rw [mul_pow,pow_succ (z 0)]
  field_simp

theorem directed_lift {s b : Bool} {c : ℝ}
    (he : ∀ᶠ z in 𝓝 (0:Pt), adj s c z (F (chart s c z)) = (z 0^m) • G z) :
    ∀ᶠ z in 𝓝 (0:Pt), 0 < sign b * z 0 →
      ∃ r > (0:ℝ), fderiv ℝ (chart s c) z (orientation s b m • G z) =
        r • F (chart s c z) := by
  filter_upwards [he] with z he hz
  refine ⟨_,orientation_pos (s := s) (c := c) hz m,?_⟩
  rw [map_smul,lift_deriv s c he (right_ne_zero_of_mul hz.ne'),mul_smul]

end Plane.BlowupJet
