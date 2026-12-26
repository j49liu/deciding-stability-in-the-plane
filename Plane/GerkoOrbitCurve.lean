import Plane.GerkoOrbit
import Plane.LoopRaysSplice

/-! # Parametrizing a periodic orbit for all real times -/

open Filter Topology Set Plane.Transverse

namespace Plane.Evolution

/-- A single return gives a globally defined periodic solution, even when
the field does not generate a complete flow. Locally at any time the solution
is a translate of the original solution at a strictly positive time. -/
theorem Returns.periodic_curve {f b : Evolution ℂ} {F : ℂ → ℂ} {x : ℂ}
    (hp : f.Returns x) (hr : f.Reverses b) (hs : f.Solves F) (hx : F x ≠ 0) :
    ∃ γ : ℝ → ℂ, (∀ t, HasDerivAt γ (F (γ t)) t) ∧
      (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧
      (∃ a b : ℝ, γ a ≠ γ b) ∧ range γ = f.Cycle x := by
  obtain ⟨T,hT,h⟩ := hp.repeat
  let γ := splice b f x
  have shift (t : ℝ) (n : ℕ) (ht : 0 ≤ t + n*T) : γ t = f.run x (t+n*T) := by
    dsimp [γ,splice]
    split
    · rename_i ht'
      rw [add_comm t, f.evolve _ _ _ (by positivity) ht' (hp.live _ (by linarith)),(h n).2]
    · rename_i ht'
      have ha := hr.backward_from (h n).1
        (show -t ∈ Icc 0 (n*T) from ⟨by linarith,by linarith⟩)
      rwa [(h n).2,show (n:ℝ)*T - -t = t+n*T by ring] at ha
  have late (t : ℝ) : ∃ n : ℕ, 0 < t+n*T := by
    obtain ⟨n,hn⟩ := exists_nat_gt (-t/T)
    exact ⟨n,by linarith [(div_lt_iff₀ hT).mp hn]⟩
  have hd (t : ℝ) : HasDerivAt γ (F (γ t)) t := by
    obtain ⟨n,hn⟩ := late t
    have ha := (hs x (t+n*T) hn.le (hp.live _ hn.le)).scomp t
      ((hasDerivAt_id' t).add_const (n*T))
    rw [one_smul,← shift _ n hn.le] at ha
    refine ha.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show -(n*T) < t by linarith)] with s hs'
    exact shift s n (by linarith)
  refine ⟨γ,hd,⟨T,hT,?_⟩,?_,?_⟩
  · intro t
    obtain ⟨n,hn⟩ := late t
    have he : t + (↑(n+1 : ℕ):ℝ)*T = t+T+n*T := by push_cast;ring
    rw [shift _ n (by linarith),shift t (n+1) (by rw [he];linarith),he]
  · by_contra! hc
    have he : γ = fun _ => x := funext fun t => (hc t 0).trans (by simp [γ,splice,f.start])
    have hd' := hd 0
    rw [he] at hd'
    exact hx (hd'.unique (hasDerivAt_const (0:ℝ) x))
  · ext y
    constructor
    · rintro ⟨t,rfl⟩
      obtain ⟨n,hn⟩ := late t
      exact ⟨t+n*T,hn.le,(shift _ n hn.le).symm⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,ite_eq_left ht⟩

end Plane.Evolution
