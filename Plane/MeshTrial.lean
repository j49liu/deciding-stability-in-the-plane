import Plane.MeshFinite
import Plane.Euler

/-! # Relating finite lists of point codes to solutions -/
namespace Plane.Euler
open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {f : Evolution E} {F : E → E} {g : Grid E} {p : Routines}
  {e R M H L d i k : ℕ} {x : E}

theorem within (hd : 0 < d) (ht : L ≤ H*d) : (L:ℝ)*(1/d) ≤ H := by
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact_mod_cast ht

variable (hr : Traces f F) (hv : Valid g p e F)
include hr hv

theorem check_trial (hb : p.bound e R M) (hd : 0 < d) (hm : 4*M ≤ d) (he : 4*B M H ≤ d)
    (ht : L ≤ H*d) (hx : ‖x - g.pt i‖ ≤ (1:ℝ)/d) (h : Trial g p e R d L i k) :
    f.live x (L*(1/(d:ℝ))) ∧ ‖f.run x (L*(1/(d:ℝ))) - g.pt k‖ ≤ (B M H:ℝ)/d := by
  obtain ⟨xs,hx₀,hxL,hstep,hmem⟩ := h
  let z (n : ℕ) := g.pt (xs[n]?.getD 0)
  have hs : Steps F R (1/(d:ℝ)) z L := fun n hn _ => hv.approx d hd _ _ (hstep n hn)
  have hh := sound hr (hv.bounds R M hb) hs (small_mesh hd hm he) (within hd ht)
    (x := x) (by simpa only [z,hx₀] using hx) (fun n hn => (hmem n (by omega)).le)
  simpa only [z,hxL,div_mul_eq_mul_div,one_mul] using hh

theorem make_trial (hb : p.bound e (R+1) M) (hd : 0 < d) (hm : 4*M ≤ d)
    (he : 4*B M H ≤ d) (ht : L ≤ H*d)
    (hl : ∀ t ∈ Icc 0 ((L:ℝ)*(1/d)), f.live (g.pt i) t ∧ ‖f.run (g.pt i) t‖ + 1 ≤ R) :
    ∃ k, Trial g p e (R+1) d L i k ∧
      ‖f.run (g.pt i) (L*(1/(d:ℝ))) - g.pt k‖ ≤ (B M H:ℝ)/d := by
  choose s hs using hv.next d hd
  let u (n : ℕ) := s^[n] i
  have hu (n : ℕ) : p.step e d (u n) (u (n+1)) := by
    simpa only [u,Function.iterate_succ_apply'] using hs (u n)
  have ht' : Steps F R (1/(d:ℝ)) (fun n => g.pt (u n)) L :=
    fun n _ _ => hv.approx d hd _ _ (hu n)
  have hR : (R:ℝ)+1 ≤ ↑(R+1:ℕ)+1 := by push_cast; linarith
  have b := hv.bounds _ _ hb
  have b' : Bounds F R M := ⟨fun _ h => b.speed _ (h.trans hR),
    fun _ _ h j => b.lip _ _ (h.trans hR) (j.trans hR)⟩
  have h0 : ‖g.pt i - g.pt (u 0)‖ ≤ (1:ℝ)/d := by simp [u]
  have hle := capture hr b' ht' (small_mesh hd hm he) (within hd ht) h0 hl
  let xs := List.ofFn (fun n : Fin (L+1) => u n)
  have hx (n) (hn : n ≤ L) : xs[n]?.getD 0 = u n := by
    unfold xs
    rw [List.getElem?_ofFn,dite_eq_left (show n < L+1 by omega)]
    rfl
  have hh : Trial g p e (R+1) d L i (u L) := by
    refine ⟨xs,hx 0 (Nat.zero_le _),hx L le_rfl,fun n hn => ?_,fun n hn => ?_⟩
    · rw [hx n hn.le,hx (n+1) hn]
      exact hu n
    · rw [hx n (by omega),Nat.cast_add,Nat.cast_one]
      exact lt_of_le_of_lt (hle _ (by omega)) (lt_add_one _)
  exact ⟨_,hh,(check_trial hr hv hb hd hm he ht (x := g.pt i)
    (by rw [sub_self,norm_zero]; positivity) hh).2⟩

end Plane.Euler
