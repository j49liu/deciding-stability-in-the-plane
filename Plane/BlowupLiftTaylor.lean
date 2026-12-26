import Plane.ResolveGrowth

/-!
# Bivariate coefficients of an arbitrary real analytic germ

On a smaller ball the expansion of a multilinear term into its coordinate
terms converges absolutely. The loss in radius is at most a factor of two,
because a term of degree n has 2^n choices of coordinates.
-/
noncomputable section
namespace Plane.BlowupLift.Taylor
open Filter Topology Finset Euler.Net AlgebraicSeries

variable {n : ℕ}

private def degree (s : Finset (Fin n)) : Fin (n+1) :=
  ⟨s.card,Nat.lt_succ_iff.mpr (by simpa using s.card_le_univ)⟩

private def part (s : Finset (Fin n)) (z : Pt) : Fin n → Pt :=
  s.piecewise (fun _ => ![z 0,0]) (fun _ => ![0,z 1])

private theorem part_norm (s : Finset (Fin n)) (z : Pt) (i : Fin n) :
    ‖part s z i‖ ≤ ‖z‖ := by
  by_cases hi : i ∈ s <;> simp [part,hi,norm_point]

private theorem part_eval (p : Isolates.Series) (s : Finset (Fin n)) (z : Pt) :
    p n (part s z) = (z 0 ^ s.card * z 1 ^ (n-s.card)) • p n (part s 1) := by
  have he : part s z = fun i => (if i ∈ s then z 0 else z 1) • part s 1 i := by
    funext i j
    by_cases hi : i ∈ s <;> fin_cases j <;> simp [part,hi]
  rw [he,(p n).map_smul_univ,prod_ite]
  have hh : (univ.filter fun i => i ∉ s) = sᶜ := by ext; simp
  simp [hh,card_compl]

private def entry (p : Isolates.Series) (n i : ℕ) : Pt :=
  ∑ s : Finset (Fin n) with s.card = i, p n (part s 1)

def coeff (p : Isolates.Series) (j : Index) : Pt := entry p (j.1+j.2) j.1

private theorem grouped (p : Isolates.Series) (z : Pt) (i : Fin (n+1)) :
    term (coeff p) z (pair ⟨n,i⟩) =
      ∑ s : Finset (Fin n) with degree s = i, p n (part s z) := by
  have he : (univ.filter fun s : Finset (Fin n) => degree s = i) =
      univ.filter (fun s : Finset (Fin n) => s.card = i.val) := by
    ext s
    simp [degree,Fin.ext_iff]
  rw [he,term,pair_apply,coeff]
  change _ • entry p (i.val+(n-i.val)) i.val = _
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt),entry,Finset.smul_sum]
  apply sum_congr rfl
  intro s hs
  rw [part_eval p s z,(mem_filter.mp hs).2]

theorem row (p : Isolates.Series) (z : Pt) (n : ℕ) :
    ∑ i : Fin (n+1), term (coeff p) z (pair ⟨n,i⟩) = p n (fun _ => z) := by
  simp_rw [grouped]
  rw [sum_fiberwise]
  unfold part
  rw [← (p n).map_add_univ]
  congr 1
  funext i j
  fin_cases j <;> simp

theorem row_bound (p : Isolates.Series) (z : Pt) (n : ℕ) :
    ∑ i : Fin (n+1), ‖term (coeff p) z (pair ⟨n,i⟩)‖ ≤ ‖p n‖ * (2*‖z‖)^n := by
  simp_rw [grouped]
  refine (sum_le_sum fun i _ => norm_sum_le _ _).trans ?_
  rw [sum_fiberwise]
  have h (s : Finset (Fin n)) : ‖p n (part s z)‖ ≤ ‖p n‖ * ‖z‖^n := by
    apply ((p n).le_opNorm _).trans
    have hp := prod_le_prod₀ (s := univ) (fun (i : Fin n) _ => norm_nonneg (part s z i))
      (fun i _ => part_norm s z i)
    exact mul_le_mul_of_nonneg_left (by simpa using hp) (norm_nonneg _)
  apply (sum_le_sum fun s _ => h s).trans
  simp [Fintype.card_finset,mul_pow,mul_left_comm]

theorem expansion {F : Pt → Pt} {p : Isolates.Series} (h : HasFPowerSeriesAt F p 0) :
    Resolve.Expansion (coeff p) F := by
  have hu : ∀ᶠ z in 𝓝 (0:Pt), (2:ℝ) • z ∈ Metric.eball 0 p.radius := by
    apply (show ContinuousAt (fun z : Pt => (2:ℝ) • z) 0 by fun_prop).eventually
    change Metric.eball 0 p.radius ∈ 𝓝 ((2:ℝ) • (0:Pt))
    rw [smul_zero]
    obtain ⟨r,hr⟩ := h
    exact Metric.eball_mem_nhds _ (hr.r_pos.trans_le hr.r_le)
  filter_upwards [hu,h.eventually_hasSum] with z hz hs
  rw [zero_add] at hs
  apply pair.hasSum_iff.mp
  apply hs.sigma_of_hasSum
  · intro n
    rw [← row]
    exact hasSum_fintype _
  apply Summable.of_norm
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun n => (hasSum_fintype _).summable,?_⟩
  rw [mem_eball_zero_iff] at hz
  have hu : Summable fun n => ‖p n‖ * (2 * ‖z‖)^n := by
    simpa [norm_smul] using p.summable_norm_mul_pow (r := ‖(2:ℝ) • z‖₊) hz
  exact hu.of_nonneg_of_le (fun n => tsum_nonneg fun _ => norm_nonneg _)
    (fun n => by rw [tsum_fintype]; exact row_bound p z n)

theorem of_analytic {F : Pt → Pt} (h : AnalyticAt ℝ F 0) : ∃ A, Resolve.Expansion A F := by
  obtain ⟨p,hp⟩ := h
  exact ⟨_,expansion hp⟩

end Plane.BlowupLift.Taylor
