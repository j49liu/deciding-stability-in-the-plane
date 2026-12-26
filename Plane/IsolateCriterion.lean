import Plane.IsolateSamples

/-!
# A finite criterion for strict polynomial lower bounds in a sector

The free input g is the sum of squares of a Taylor polynomial restricted
to a sector. A level k is chosen away from critical values in the field
of rational functions. Only the last positive level needs a finite mesh.
-/
noncomputable section
namespace Plane.Isolates.Level
open Polynomial Set
open Plane.Focal.Exact (algebraicNames)

def level (g : Fn) (n k : ℕ) (t u : ℝ) := g t u - ((k+2:ℕ):ℝ) * t^(2*n)

def Enough (g : Fn) (n : ℕ) :=
  ∀ k, ∃ r > (0:ℝ), ∀ t ∈ Ioo 0 r, ∀ u ∈ unit, 0 < level g n k t u

def CheckLevel (g : Fn) (n k : ℕ) (p : Code) :=
  ∀ i < 4*n+weight p+1, ∀ l < 4*n+weight p+1, run p i l = level g n k i l

def Verify (g : Fn) (n k : ℕ) (p A B R : Code) (j x m b : ℕ) :=
  CheckLevel g n k p ∧ CheckRegular p A B R j ∧
    0 < read x ∧ read x < 1 ∧ (bound R * read x)^2 < (run R 0 0)^2 ∧ Grid p (read x) m b

def Pass (g : Fn) (n x : ℕ) := ∃ k p A B R j m b, Verify g n k p A B R j x m b

variable {g : Fn} {n k : ℕ}

theorem Pass.sound {x : ℕ} (h : Pass g n x) (hd : Degree (4*n) g) :
    0 < read x ∧ ∀ t ∈ Ioo 0 (read x), ∀ u ∈ unit, 2 * t^(2*n) < g t u := by
  obtain ⟨k,p,A,B,R,j,m,b,hp,hc,hx,hx',hr,hg⟩ := h
  have hv := propagate hc.out hx hx'.le hr hg
  have hl : Degree (4*n) (level g n k) :=
    hd.sub (((Degree.const _ 0).mul (Degree.fst.pow (2*n))).weaken (by omega))
  have he : ∀ t u, run p t u = level g n k t u :=
    ((Degree.code p).weaken (Nat.le_add_left _ _)).equal
      (hl.weaken (Nat.le_add_right _ _)) hp
  refine ⟨hx,fun t ht u hu => ?_⟩
  have hh := hv t (Ioo_subset_Ioc_self ht) u hu
  rw [he,level] at hh
  exact (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ ↑(k+2:ℕ) by simp)
    (by exact pow_nonneg ht.1.le _ : 0 ≤ t^(2*n))).trans_lt (sub_pos.mp hh)

private theorem prepare (P : Bi) (n : ℕ) :
    ∃ k p A B R j, (∀ t u, run p t u = ev t u P - ((k+2:ℕ):ℝ)*t^(2*n)) ∧
      (∀ t u, Regular p A B R j t u) ∧ run R 0 0 ≠ 0 := by
  obtain ⟨k,U,V,Q,hQ,hb⟩ := certificate P (a := X ^ (2*n)) (pow_ne_zero _ X_ne_zero)
  obtain ⟨M,hm,hn⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ 0
  simp only [_root_.map_zero,sub_zero,X_dvd_iff] at hm hn
  obtain ⟨p,hp⟩ := onto (moved P (X ^ (2*n)) k)
  obtain ⟨A,hA⟩ := onto U
  obtain ⟨B,hB⟩ := onto V
  obtain ⟨R,hR⟩ := onto (C M)
  refine ⟨k,p,A,B,R,Q.rootMultiplicity 0,?_,?_,?_⟩
  · intro t u
    erw [run,hp,moved,_root_.map_sub (ev t u),ev_C,_root_.map_mul,map_natCast,_root_.map_pow,run_X]
  · intro t u
    have he := congrArg (ev t u) hb
    erw [hm,critical,_root_.map_add,_root_.map_mul,_root_.map_mul,_root_.map_mul,
      _root_.map_mul,ev_X,_root_.map_sub (ev t u) 1 X,map_one (ev t u),ev_X,ev_C,_root_.map_mul,
      _root_.map_pow,run_X] at he
    simp only [Regular,run,slope,hp,hR,hA,hB,ev_C]
    exact he
  · rw [run,hR,ev_C]
    change eval₂ κ 0 M ≠ 0
    rw [eval₂_at_zero]
    exact (map_ne_zero_iff κ κ.injective).mpr hn

theorem Enough.pass (h : Enough g n) (P : Bi) (he : ∀ t u, ev t u P = g t u) :
    ∃ x, Pass g n x := by
  obtain ⟨k,p,A,B,R,j,hp,hr,hz⟩ := prepare P n
  have hv (t u : ℝ) : run p t u = level g n k t u := by rw [hp,he,level]
  obtain ⟨r,hr',hs⟩ := h k
  have hb := bound_nonneg R
  have ha : 0 < |run R 0 0| / (bound R + 1) := div_pos (abs_pos.mpr hz) (by positivity)
  obtain ⟨q,hq,hq'⟩ := exists_pos_rat_lt (lt_min (lt_min hr' one_pos) ha)
  obtain ⟨x,hx⟩ := algebraicNames.rat q
  change read x = (q:ℝ) at hx
  have hx' : 0 < read x := hx ▸ (by exact_mod_cast hq : 0 < (q:ℝ))
  rw [← hx] at hq'
  obtain ⟨⟨hd,ho⟩,hl⟩ := (and_congr_left' lt_min_iff).mp (lt_min_iff.mp hq')
  obtain ⟨m,b,hg⟩ := grid_complete (p := p) (x := read x)
    (fun u hu => by rw [hv];exact hs _ ⟨hx',hd⟩ _ hu)
  refine ⟨x,k,p,A,B,R,j,m,b,fun i _ l _ => hv _ _,fun i _ l _ => hr _ _,
      hx',ho,?_,hg⟩
  rw [sq_lt_sq,abs_of_nonneg (mul_nonneg hb hx'.le)]
  nlinarith [(lt_div_iff₀ (show 0 < bound R + 1 by positivity)).mp hl]

end Plane.Isolates.Level
