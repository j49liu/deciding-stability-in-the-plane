import Plane.AlgebraicSeriesOracle

/-!
# Taylor remainders on a specified disk

The graph for a germ need only provide some radius 1/(d+1) and one
degree cutoff N beyond which the absolute tail at this radius is at
most one. Exact algebraic comparisons bound the remaining coefficients.
-/
noncomputable section
namespace Plane.AlgebraicSeries
open Euler Euler.Net Focal.Exact ChooseRay Finset

abbrev Disk := ℕ → ℕ → ℕ → Prop

def Disk.Enumerable (u : Disk) :=
  REPred (fun z : ℕ × ℕ × ℕ => u z.1 z.2.1 z.2.2)

def Tail (A : Index → Pt) (d N : ℕ) :=
  ∀ s : Finset Index, (∀ i ∈ s, N ≤ i.1+i.2) →
    ∑ i ∈ s, rad d ^ (i.1+i.2) * ‖A i‖ ≤ 1

structure Germ (g : Isolates.Graph) (u : Disk) (e : ℕ) (A : Index → Pt) (F : Pt → Pt) : Prop
    extends Coefficients g e A where
  zero : F 0 = 0
  stop : ∃ d N, u e d N
  valid : ∀ d N, u e d N → Tail A d N ∧ ∀ z, ‖z‖ ≤ rad d → HasSum (term A z) (F z)

def Box (g : Isolates.Graph) (e N M : ℕ) :=
  ∀ i < N, ∀ j < N, ∃ a, g e i j a ∧ ‖vector a‖ < M

def cost (d N M k : ℕ) := (N*N*M+1)*(d+1)^(k+1)

def tails (g : Isolates.Graph) (u : Disk) : Tails :=
  fun e k d C => ∃ N M, u e d N ∧ Box g e N M ∧ cost d N M k = C

variable {g : Isolates.Graph} {u : Disk} {e d N M : ℕ} {A : Index → Pt} {F : Pt → Pt}

theorem Coefficients.box (h : Coefficients g e A) (N : ℕ) : ∃ M, Box g e N M := by
  obtain ⟨C,hC⟩ := (((range N ×ˢ range N).finite_toSet).image (fun i => ‖A i‖)).bddAbove
  obtain ⟨M,hM⟩ := exists_nat_gt C
  refine ⟨M,fun i hi j hj => ?_⟩
  obtain ⟨a,ha⟩ := h.get i j
  refine ⟨a,ha,?_⟩
  rw [h.exactCoeff _ _ _ ha]
  exact lt_of_le_of_lt (hC ⟨(i,j),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,rfl⟩) hM

theorem Coefficients.majorant (h : Coefficients g e A) (hb : Box g e N M) (ht : Tail A d N) :
    Majorant A (rad d) (↑(N*N*M+1:ℕ)) := by
  intro s
  have hr := rad_pos d
  have hu : rad d ≤ 1 := by rw [rad,div_le_one (by positivity)]; simp
  rw [← sum_filter_add_sum_filter_not s (fun i => i.1+i.2 < N)]
  push_cast
  refine add_le_add ?_ (ht _ (fun i hi => not_lt.mp (mem_filter.mp hi).2))
  have hs : s.filter (fun i => i.1+i.2 < N) ⊆ range N ×ˢ range N := by
    intro i hi
    have hi := (mem_filter.mp hi).2
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  calc
    _ ≤ ∑ _ ∈ range N ×ˢ range N, (M:ℝ) := by
      refine (sum_le_sum (g := fun _ => (M:ℝ)) ?_).trans
        (sum_le_sum_of_subset_of_nonneg hs (by intros;positivity))
      intro i hi
      obtain ⟨hi,hj⟩ := mem_product.mp (hs hi)
      obtain ⟨a,ha,hb⟩ := hb _ (mem_range.mp hi) _ (mem_range.mp hj)
      rw [h.exactCoeff _ _ _ ha] at hb
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.le hu)).trans hb.le
    _ = _ := by simp [nsmul_eq_mul]

theorem Coefficients.exact (h : Coefficients g e A) (k : ℕ) (q : ℕ → Isolates.Coeff)
    (hq : ∀ i < k+1, g e i (k-i) (q i)) (z : Pt) :
    series A k (fun _ => z) = Isolates.homogeneous algebraicNames.val q k z := by
  rw [diagonal,Isolates.homogeneous,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl (fun i _ => ?_)
  rw [term,pair_apply,← h.exactCoeff _ _ _ (hq i i.isLt)]
  rfl

theorem Germ.program (h : Germ g u e A F) :
    Isolates.Program algebraicNames.val g e F (series A) := by
  obtain ⟨d,N,hN⟩ := h.stop
  obtain ⟨ht,hs⟩ := h.valid _ _ hN
  obtain ⟨M,hM⟩ := h.box N
  exact ⟨h.zero,(h.majorant hM ht).expansion (rad_pos _) hs,h.get,h.exact⟩

theorem Germ.bounds (h : Germ g u e A F) :
    Tails.Bounds (tails g u) e F (series A) := by
  constructor
  · intro k
    obtain ⟨d,N,hN⟩ := h.stop
    obtain ⟨M,hM⟩ := h.box N
    exact ⟨d,_,N,M,hN,hM,rfl⟩
  · rintro k d _ ⟨N,M,hN,hM,rfl⟩ z hz
    obtain ⟨ht,hs⟩ := h.valid _ _ hN
    refine ((h.majorant hM ht).remainder (rad_pos _) hz (hs z hz) (k+1)).trans_eq ?_
    rw [cost,rad,div_eq_mul_inv,inv_div,div_one,mul_pow]
    push_cast
    ring

end Plane.AlgebraicSeries
