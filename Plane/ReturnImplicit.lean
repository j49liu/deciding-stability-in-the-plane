import Plane.ReturnIndicial

/-!
# Finite jet tests on Noetherian chains

We use the lifted coefficient ring abstractly. A graph evaluation takes
values in formal series and obeys the ordinary chain rule. Analytic
parametrization and coefficient computation are separate from this result.
-/
noncomputable section
namespace Plane.Return.Indicial
open PowerSeries Finset

variable {R : Type*} [CommRing R]

def prefixes (v : ℕ → R) : ℕ →o Ideal R where
  toFun m := Ideal.span (Set.range fun i : Fin m => v i)
  monotone' := by
    intro m n hmn
    apply Ideal.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.castLE hmn,rfl⟩

theorem prefix_contains [IsNoetherianRing R] (v : ℕ → R) :
    ∃ m, ∀ i, v i ∈ prefixes v m := by
  obtain ⟨m,hm⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) (prefixes v)
  refine ⟨m, fun i => ?_⟩
  rw [hm (m+i+1) (by omega)]
  exact Ideal.subset_span ⟨⟨i,by omega⟩,rfl⟩

/-- A finite prefix detects simultaneous vanishing after *any*
specialization. Applied to symbolic focal quantities, this is the
nonuniform fixed-format cutoff in the linear rotation case. -/
theorem finite_prefix [IsNoetherianRing R] (v : ℕ → R) :
    ∃ m, ∀ {S : Type*} [CommRing S] (ρ : R →+* S),
      (∀ i, ρ (v i) = 0) ↔ ∀ i < m, ρ (v i) = 0 := by
  obtain ⟨m,hm⟩ := prefix_contains v
  refine ⟨m,fun ρ => ⟨fun h i _ => h i,fun h i => ?_⟩⟩
  have hle : prefixes v m ≤ RingHom.ker ρ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact h j j.isLt
  exact hle (hm i)

/-- Ascending ideal stabilization gives a monic relation among
successive iterates, even if the first iterate is already zero. -/
theorem monic_relation [IsNoetherianRing R] (v : ℕ → R) :
    ∃ (m : ℕ) (c : ℕ → R), c m = 1 ∧ ∑ i ∈ range (m+1), c i * v i = 0 := by
  obtain ⟨m,hm⟩ := prefix_contains v
  obtain ⟨d,hd⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hm m)
  let c (i : ℕ) := if h : i < m then -d ⟨i,h⟩ else 1
  have hcm : c m = 1 := by simp [c]
  refine ⟨m,c,hcm,?_⟩
  rw [sum_range_succ,hcm,one_mul,← Fin.sum_univ_eq_sum_range (fun i => c i * v i)]
  have hc (i : Fin m) : c i = -d i := by simp [c,i.isLt]
  simp only [hc,neg_mul,sum_neg_distrib,hd,neg_add_cancel]

/-- The formal identities supplied by a nonsingular graph P(x,ψ(x)) = 0,
for A = x^a P. In particular g(A_y) = X^a u. -/
structure Graph (A : R) (Dx Dy : R → R) (g : R →+* PowerSeries ℝ)
    (a : ℕ) (u ψ : PowerSeries ℝ) : Prop where
  vanishes : g A = 0
  transverse : g (Dy A) = X ^ a * u
  unit : constantCoeff u ≠ 0
  chain : ∀ B, derivative (g B) = g (Dx B) + derivative ψ * g (Dy B)

variable {A : R} {Dx Dy : R → R} {g : R →+* PowerSeries ℝ}
    {a : ℕ} {u ψ : PowerSeries ℝ}

def tangent (A : R) (Dx Dy : R → R) (B : R) := Dy A * Dx B - Dx A * Dy B

theorem Graph.restrict_step (G : Graph A Dx Dy g a u ψ) (B : R) :
    g (tangent A Dx Dy B) = step a u (g B) := by
  have he := G.chain A
  rw [G.vanishes,map_zero,G.transverse] at he
  have hd := eq_neg_of_add_eq_zero_left he.symm
  rw [tangent,map_sub,map_mul,map_mul,G.transverse,hd,step,G.chain]
  ring

theorem Graph.iterate (G : Graph A Dx Dy g a u ψ) (B : R) (i : ℕ) :
    g ((tangent A Dx Dy)^[i] B) = (step a u)^[i] (g B) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',G.restrict_step,ih,Function.iterate_succ_apply']

theorem Graph.relation (G : Graph A Dx Dy g a u ψ) {m : ℕ} {c : ℕ → R} {B : R}
    (h : ∑ i ∈ range (m+1), c i * (tangent A Dx Dy)^[i] B = 0) :
    Relation m a (fun i => g (c i)) u (g B) := by
  simpa only [map_sum,map_mul,G.iterate,map_zero,Relation] using congrArg g h

/-- The same identity test works for every monic certificate supplied by
the lifted ring. The window has length at most m*a, including a = 0. -/
theorem Graph.test (G : Graph A Dx Dy g a u ψ) {m : ℕ} {c : ℕ → R} {B : R}
    (hc : c m = 1)
    (h : ∑ i ∈ range (m+1), c i * (tangent A Dx Dy)^[i] B = 0) :
    ∃ k ≤ m*a, Window m a (fun i => g (c i)) k ∧
      (g B = 0 ↔ ∀ j < cutoff m (indicial m a k (fun i => g (c i)) (constantCoeff u)),
        coeff j (g B) = 0) := by
  obtain ⟨k,w⟩ := first_window (c := fun i => g (c i)) (m := m) (by simp [hc]) a
  exact ⟨k,w.bounded,w,w.zero_iff (G.relation h) G.unit⟩

theorem Graph.implicit_identity [IsNoetherianRing R] (G : Graph A Dx Dy g a u ψ) (B : R) :
    ∃ (m : ℕ) (c : ℕ → R), c m = 1 ∧
      (∑ i ∈ range (m+1), c i * (tangent A Dx Dy)^[i] B = 0) ∧
      ∃ k ≤ m*a, Window m a (fun i => g (c i)) k ∧
        (g B = 0 ↔ ∀ j < cutoff m (indicial m a k (fun i => g (c i)) (constantCoeff u)),
          coeff j (g B) = 0) := by
  obtain ⟨m,c,hc,h⟩ := monic_relation (fun i => (tangent A Dx Dy)^[i] B)
  exact ⟨m,c,hc,h,G.test hc h⟩

open Filter Topology

/-- Analytic version. The coefficient compatibility hypothesis specifies
the chain evaluation for the restricted analytic function. -/
theorem Graph.analytic_test (G : Graph A Dx Dy g a u ψ) {m : ℕ} {c : ℕ → R} {B : R}
    (hc : c m = 1)
    (h : ∑ i ∈ range (m+1), c i * (tangent A Dx Dy)^[i] B = 0)
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {b : ℝ → ℝ} (hp : HasFPowerSeriesAt b p 0)
    (hb : ∀ j, p.coeff j = coeff j (g B)) :
    ∃ k ≤ m*a, Window m a (fun i => g (c i)) k ∧
      ((∀ᶠ r in 𝓝 (0 : ℝ), b r = 0) ↔
        ∀ j < cutoff m (indicial m a k (fun i => g (c i)) (constantCoeff u)),
          p.coeff j = 0) := by
  obtain ⟨k,hk,w,ht⟩ := G.test hc h
  refine ⟨k,hk,w,?_⟩
  simp only [hb,hp.locally_zero_iff,← ht]
  rw [PowerSeries.ext_iff]
  simp only [← hb,FormalMultilinearSeries.coeff_eq_zero,map_zero]
  exact ⟨fun h j => by rw [h]; rfl,fun h => funext h⟩

end Plane.Return.Indicial
