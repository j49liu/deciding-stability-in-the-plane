import Plane.ResolveBranches
import Plane.ResolveCenter

/-! # The derivative test along persistent branches -/
noncomputable section
namespace Plane.Resolve
open Euler.Net AlgebraicSeries BlowupJet Filter Topology

structure Center (F : GermMap) (m : ℕ) (k : Fin 2) (ψ : ℝ → ℝ) : Prop where
  analytic : AnalyticAt ℝ ψ 0
  zero : ψ 0 = 0
  root : ∀ᶠ x in 𝓝 (0:ℝ), along F k (m-1) ψ x = 0
  unique : ∀ᶠ z in 𝓝 (0:Pt),
    iteratedDeriv (m-1) (fun y => F ![z 0,y] k) (z 1) = 0 ↔ z 1 = ψ (z 0)

variable {A : Jet} {F G : GermMap} {a t m j : ℕ} {k l : Fin 2} {ψ φ : ℝ → ℝ} {c : ℝ}

theorem Expansion.makeCenter (h : Expansion A F) (ho : Order A m) (hm : 0 < m)
    (hk : A (0,m) k ≠ 0) : ∃ ψ, Center F m k ψ := by
  obtain ⟨ψ,ha,hz,hr,hu⟩ := h.center_curve hm (fun i hi => ho.low (0,i) (by simpa)) hk
  exact ⟨ψ,ha,hz,hr,hu⟩

theorem Expansion.along_analytic (h : Expansion A F) (hφ : AnalyticAt ℝ φ 0) (hz : φ 0 = 0)
    (k : Fin 2) (j : ℕ) : AnalyticAt ℝ (along F k j φ) 0 := by
  have hl : AnalyticAt ℝ (fun x => (![x,φ x] : Pt)) 0 := by
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact analyticAt_id
    · exact hφ
  exact (h.partial_analytic k j).comp_of_eq hl (by funext i; fin_cases i <;> simp [hz])

theorem Expansion.along_shift (h : Expansion A F) (ho : Order A m)
    (ht : ∀ᶠ z in 𝓝 (0:Pt), F (chart false c z) = z 0 ^ m • G z)
    (hg : Center G m k φ) (l : Fin 2) (hj : j < m) :
    along F l j (shift c φ) =ᶠ[𝓝 0] fun x => x^(m-j) * along G l j φ x := by
  refine along_step ht hg.analytic hg.zero hj ?_
  rw [h.axis_deriv,ho.low (0,j) (by simpa)]
  simp

theorem Center.compatible (hf : Center F m k ψ) (h : Expansion A F) (ho : Order A m)
    (hm : 0 < m) (ht : ∀ᶠ z in 𝓝 (0:Pt), F (chart false c z) = z 0 ^ m • G z)
    (hg : Center G m k φ) : ψ =ᶠ[𝓝 0] shift c φ := by
  have hs := graph_near (shift_analytic hg.analytic c) (by simp [shift])
  filter_upwards [hs.eventually hf.unique,hg.root,
    h.along_shift ho ht hg k (show m-1 < m by omega)] with x hx hy he
  apply Eq.symm
  apply hx.mp
  exact he.trans (by rw [hy,mul_zero])

theorem Bad.large_order (h : Bad A F false m t) (hn : Minimal (2*m+1))
    (hk : A (0,m) k ≠ 0) (hp : Center F m k ψ)
    (l : Fin 2) (hj : j < m) (n : ℕ) : (n : ℕ∞) ≤ analyticOrderAt (along F l j ψ) 0 := by
  induction n generalizing A F t ψ with
  | zero => simp
  | succ n ih =>
    obtain ⟨_,ho,hm,c,G,ht,hg⟩ := h.next hn
    obtain ⟨_,ho',_⟩ := hg.next hn
    have hk' : child A m false c (0,m) k ≠ 0 := by rw [vertical];exact hk
    obtain ⟨φ,hφ⟩ := hg.expansion.makeCenter ho' hm hk'
    have he : along F l j ψ =ᶠ[𝓝 0] (id : ℝ → ℝ)^(m-j) * along G l j φ := by
      filter_upwards [hp.compatible h.expansion ho hm ht hφ,
        h.expansion.along_shift ho ht hφ l hj] with x hx hx'
      exact (show along F l j ψ x = along F l j (shift c φ) x by simp [along,hx]).trans hx'
    have hv := ih hg hk' hφ
    have ha := hg.expansion.along_analytic hφ.analytic hφ.zero l j
    rw [analyticOrderAt_congr he,analyticOrderAt_mul (analyticAt_id.pow _) ha,
      analyticOrderAt_pow analyticAt_id,analyticOrderAt_id,nsmul_eq_mul,mul_one,
      Nat.cast_succ,add_comm (n:ℕ∞)]
    exact add_le_add (by exact_mod_cast (show 1 ≤ m-j by omega)) hv

theorem Bad.impossible (h : Bad A F false m t) (hn : Minimal (2*m+1)) : False := by
  obtain ⟨_,ho,hm,_⟩ := h.next hn
  obtain ⟨i,hi,hp⟩ := h.left
  obtain rfl : i = m := le_antisymm hi (by simpa using ho.le hp)
  have he : ∃ k, A (0,i) k ≠ 0 := by
    by_contra! he
    exact hp (funext he)
  obtain ⟨k,hk⟩ := he
  obtain ⟨ψ,hψ⟩ := h.expansion.makeCenter ho hm hk
  apply h.stuck
  refine .mark ⟨hm,hp,hψ.analytic,hψ.zero,?_⟩
  intro l j hj
  apply analyticOrderAt_eq_top.mp
  exact top_unique (ENat.forall_natCast_le_iff_le.mp fun n _ =>
    h.large_order hn hk hψ l hj n)

end Plane.Resolve
