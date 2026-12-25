import Plane.MeshTrial

/-! # Exact meanings of the two finite searches on valid names -/
namespace Plane.Euler
open Set Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {f : Evolution E} {F : E → E} {g : Grid E} {p : Routines} {e : ℕ}
  (hr : Traces f F) (hv : Valid g p e F)
include hr hv

theorem entry_spec (a b m t : ℕ) (hb : 0 < b) :
    Entry g p e a b m t ↔ f.Enters ((a:ℝ)/b) (1/(m+1)) t := by
  constructor
  · rintro ⟨R,M,d,hR,hd,hm,he,h⟩ x hx
    obtain ⟨j,hj,hxj⟩ := g.cover _ _ _ hb hd x hx
    obtain ⟨k,hk,hk'⟩ := h j hj
    obtain ⟨hl,ht⟩ := check_trial hr hv hR hd hm he le_rfl hxj hk
    have ht' : ((t*d:ℕ):ℝ)*(1/d) = t := by rw [Nat.cast_mul]; field_simp
    rw [ht'] at hl ht
    exact ⟨hl,by linarith [norm_le_norm_add_norm_sub (g.pt k) (f.run x t),
      norm_sub_rev (f.run x t) (g.pt k)]⟩
  · intro h
    obtain ⟨ε,hε,hmargin⟩ := margin (by positivity) h
    obtain ⟨R,hR⟩ := cylinder (isCompact_closedBall (0:E) ((a:ℝ)/b))
      (T := t) (f := f) (fun x hx => (h x (mem_closedBall_zero_iff.mp hx)).1)
    obtain ⟨M,hM⟩ := hv.get (R+1)
    obtain ⟨n,hn,hm,he,herr⟩ := fine M t 1 one_pos hε
    simp only [one_mul] at hn hm he herr
    refine ⟨R+1,M,n,hM,hn,hm,he,fun j hj => ?_⟩
    have hpt := g.inside a b n hb hn j hj
    have ht : ((t*n:ℕ):ℝ)*(1/n) = t := by rw [Nat.cast_mul]; field_simp
    have hc := hR _ (mem_closedBall_zero_iff.mpr hpt)
    obtain ⟨k,hk,hk'⟩ := make_trial hr hv hM hn hm he le_rfl
      (i := g.net a b n j) (by rw [ht]; exact hc)
    rw [ht] at hk'
    exact ⟨k,hk,by linarith [hmargin _ hpt,
      norm_le_norm_add_norm_sub (f.run (g.pt (g.net a b n j)) t) (g.pt k)]⟩

theorem exit_spec (m k : ℕ) :
    Exit g p e m k ↔ f.Violates (1/(k+1)) (1/(m+1)) := by
  constructor
  · rintro ⟨R,M,d,H,L,i,j,hR,hd,hm,he,hL,hi,h,hj⟩
    obtain ⟨hl,ht⟩ := check_trial hr hv hR hd hm he hL (x := g.pt i)
      (by rw [sub_self,norm_zero]; positivity) h
    refine ⟨g.pt i,hi,_,by positivity,hl,?_⟩
    linarith [norm_le_norm_add_norm_sub (f.run (g.pt i) (L*(1/(d:ℝ)))) (g.pt j)]
  · rw [f.violates_iff_dense g.dense]
    rintro ⟨i,hi,q,hq,hl,ht⟩
    obtain ⟨R,hR⟩ := cylinder (isCompact_singleton (x := g.pt i))
      (f := f) (T := q) (fun _ h => by rwa [mem_singleton_iff.mp h])
    obtain ⟨M,hM⟩ := hv.get (R+1)
    obtain ⟨H,hH⟩ := exists_nat_gt (q:ℝ)
    obtain ⟨d,L,hd,hm,he,herr,hL⟩ := refine_time hq M H (half_pos (sub_pos.mpr ht))
    have hs : L ≤ H*d := by
      have hh := hL.le.trans hH.le
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at hh
      exact_mod_cast hh
    obtain ⟨j,hj,hj'⟩ := make_trial hr hv hM hd hm he hs (i := i)
      (by rw [hL]; exact hR _ (mem_singleton _))
    rw [hL] at hj'
    refine ⟨R+1,M,d,H,L,i,j,hM,hd,hm,he,hs,hi,hj,?_⟩
    linarith [norm_le_norm_add_norm_sub (g.pt j) (f.run (g.pt i) q),
      norm_sub_rev (f.run (g.pt i) q) (g.pt j)]

end Plane.Euler
