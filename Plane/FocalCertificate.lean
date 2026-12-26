import Plane.FocalCode

/-! # Certificates for the first nonzero focal quantity -/
noncomputable section
namespace Plane.Focal.Exact
open Finset

/-- A name enumerates exact coefficient lists for the homogeneous jets.
Several lists may represent the same jet. -/
structure Oracle where
  gives : ℕ → ℕ → Jet → Prop
  re : REPred (fun p : ℕ × ℕ × Jet => gives p.1 p.2.1 p.2.2)

variable (D : Exact) (o : Oracle)

def Matches (F : ℕ → Vector Unit) (i : ℕ) (j : Jet) :=
  (fun a z => (F i a z).re) = D.row (i+1) j.1 ∧
  (fun a z => (F i a z).im) = D.row (i+1) j.2

structure Accurate (e : ℕ) (F : ℕ → Vector Unit) : Prop where
  available : ∀ i, ∃ j, o.gives e i j
  correct : ∀ i j, o.gives e i j → D.Matches F i j

def contribution (w : Witness) (u : List Jet) (j k i : ℕ) :=
  D.slope (i+2) (D.entries w i) k
    (D.value (j-i+1) (u.getD (j-i) ([],[])).1 k)
    (D.value (j-i+1) (u.getD (j-i) ([],[])).2 k)

def check (w : Witness) (u : List Jet) (N b j k : ℕ) :=
  ∑ i ∈ range (j+1), D.contribution w u j k i =
    if j = N then D.val b * (1 + (k:ℝ)^2)^(j/2+1) else 0

def Certificate (e N b : ℕ) (w : Witness) (u : List Jet) :=
  (∀ i < N+1, o.gives e i (u.getD i ([],[]))) ∧
    ∀ j < N+1, ∀ k < j+3, D.check w u N b j k

def Test (P : ℝ → Prop) (e : ℕ) :=
  ∃ m b w u, P (D.val b) ∧ D.Certificate o e (2*(m+1)) b w u

def spike (N b j : ℕ) (_ : Unit) := if j = N then D.val b else 0

theorem spike_mem (N b i : ℕ) : D.spike N b i ∈ D.algebra := by
  by_cases h : i = N
  · rw [show D.spike N b i = fun _ => D.val b by funext; simp [spike,h]]
    exact D.named b
  · rw [show D.spike N b i = 0 by funext; simp [spike,h]]
    exact D.algebra.zero_mem

theorem spike_odd {N : ℕ} (hN : Even N) (b i : ℕ) (hi : Odd i) :
    D.spike N b i = 0 := by
  have h : i ≠ N := by rintro rfl; exact Nat.not_odd_iff_even.mpr hN hi
  funext
  simp [spike,h]

variable {D o} {e N b : ℕ} {w : Witness} {u : List Jet} {F : ℕ → Vector Unit}

theorem Accurate.field (h : D.Accurate o e F) (i : ℕ) :
    Field D.algebra (i+1) (F i) := by
  obtain ⟨j,hj⟩ := h.available i
  obtain ⟨hx,hy⟩ := h.correct i j hj
  rw [Field,hx,hy]
  exact ⟨D.row_form _ _,D.row_form _ _⟩

theorem Accurate.check_iff (h : D.Accurate o e F)
    (hu : ∀ i < N+1, o.gives e i (u.getD i ([],[]))) (w : Witness) (b j : ℕ)
    (hj : j < N+1) (hN : Even N) :
    (∀ k < j+3, D.check w u N b j k) ↔
      ∑ i ∈ range (j+1), Lie (D.candidate w i) (F (j-i)) =
        scale (D.spike N b j) (radial (j+2)) := by
  let L := ∑ i ∈ range (j+1), Lie (D.candidate w i) (F (j-i))
  let R := scale (D.spike N b j) (radial (j+2))
  have hs (k : ℕ) : D.check w u N b j k ↔ L () (line k) = R () (line k) := by
    have he (i : ℕ) (hi : i ∈ range (j+1)) :
        D.contribution w u j k i = Lie (D.candidate w i) (F (j-i)) () (line k) := by
      obtain ⟨hx,hy⟩ := h.correct (j-i) _ (hu (j-i) (by omega))
      rw [contribution,D.value_eq,D.value_eq,← hx,← hy,D.slope_eq]
      rfl
    have hr : R () (line k) = if j = N then D.val b * (1 + (k:ℝ)^2)^(j/2+1) else 0 := by
      have hn : ‖line k‖^2 = 1+(k:ℝ)^2 := by rw [← rad_eq ()];simp [rad,line]
      by_cases h : j = N
      · simp only [R,scale,spike,ite_eq_left h,radial,pow_mul,hn,
          show (j+2)/2 = j/2+1 by omega]
      · simp [R,scale,spike,h]
    rw [check,hr,sum_congr rfl he]
    simp [L,Finset.sum_apply]
  constructor
  · intro hc
    have hl : Form D.algebra (j+2) L := by
      apply Form.sum
      intro i hi
      have := mem_range.mp hi
      have ht := (D.row_form (i+2) (D.entries w i)).lie (h.field (j-i))
      rwa [show i+2-1+(j-i+1) = j+2 by omega] at ht
    have hr : Form D.algebra (j+2) R := by
      by_cases hj : j = N
      · have he : Even (j+2) := hj.symm ▸ hN.add (by decide : Even 2)
        obtain ⟨m,hm⟩ := he
        have hv := Form.radial_even D.algebra m
        rw [two_mul,← hm] at hv
        exact hv.smul (D.spike_mem N b j)
      · rw [show R = 0 by funext; simp [R,scale,spike,hj]]
        exact Form.zero _
    have hh := (hl.sub hr).samples () (fun k hk => sub_eq_zero.mpr ((hs k).mp (hc k hk)))
    funext a z
    exact sub_eq_zero.mp (hh z)
  · intro he k _
    exact (hs k).mpr (congrFun (congrFun he ()) _)


theorem Accurate.sound (h : D.Accurate o e F) (hJ : F 0 = J)
    {P : ℝ → Prop} (ht : D.Test o P e) :
    ∃ V c, Recursion D.algebra F V c ∧ ∃ n, (∀ i < n, focal c () i = 0) ∧ P (focal c () n) := by
  obtain ⟨m,b,w,u,hp,hu,hc⟩ := ht
  let N := 2*(m+1)
  have hn : Even N := even_two_mul _
  have h0 : 0 < N := by unfold N; omega
  have hz : D.spike N b 0 = 0 := by funext; simp [spike,h0.ne]
  obtain ⟨V,c,hv,he⟩ := complete_prefix hJ h.field
    (V := D.candidate w) (N := N) (fun i => D.row_form (i+2) _)
    (D.spike_mem N b) (D.spike_odd hn b) (D.start w) hz
    (fun j hj => (h.check_iff hu w b j (by omega) hn).mp (hc _ (by omega)))
  refine ⟨V,c,hv,N+1,?_,?_⟩
  · rintro (_|i) hi
    · rfl
    · rw [focal,he i (by omega),spike,ite_eq_right (by omega)]
  · rw [focal,he N le_rfl,spike,ite_eq_left rfl]
    exact hp

theorem Accurate.complete (h : D.Accurate o e F)
    {P : ℝ → Prop} (hP : ¬P 0) {V c} (q : Recursion D.algebra F V c)
    (hh : ∃ n, (∀ i < n, focal c () i = 0) ∧ P (focal c () n)) :
    D.Test o P e := by
  obtain ⟨n,hh,hp⟩ := hh
  cases n with
  | zero => exact (hP hp).elim
  | succ N =>
    change P (c N ()) at hp
    have hn : c N () ≠ 0 := fun he => hP (he ▸ hp)
    have hN : Even N := Nat.not_odd_iff_even.mp
      (fun ho => hn (by rw [q.odd N ho];rfl))
    have h0 : N ≠ 0 := fun he => hn (by rw [he,q.initial];rfl)
    obtain ⟨m,hm⟩ : ∃ m, N = 2*(m+1) := by
      obtain ⟨k,hk⟩ := hN
      exact ⟨k-1,by omega⟩
    obtain ⟨b,hb⟩ := q.coeff N
    obtain ⟨w,hw⟩ := D.represents_prefix q.form q.base N
    choose g hg using h.available
    let u := List.ofFn (fun i : Fin (N+1) => g i)
    have hu (i : ℕ) (hi : i < N+1) : o.gives e i (u.getD i ([],[])) := by
      rw [show u.getD i ([],[]) = g i by exact table_get g _ hi]
      exact hg i
    refine ⟨m,b,w,u,by rwa [hb],?_⟩
    rw [← hm]
    refine ⟨hu,fun j hj => (h.check_iff hu w b j hj hN).mpr ?_⟩
    have he : D.spike N b j = c j := by
      funext a
      cases a
      by_cases he : j = N
      · rw [he,spike,ite_eq_left rfl,hb]
      · rw [spike,ite_eq_right he]
        exact (hh (j+1) (by omega)).symm
    rw [he,← q.identity j]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [hw _ (by omega)]

theorem Accurate.decides (h : D.Accurate o e F) (hJ : F 0 = J)
    {f : ℂ → ℂ} (hf : Taylor F () f) (hr : Return.Rotation.Field f) :
    (D.Test o (fun x => x < 0) e ↔ ODE.LAS f) ∧
    (D.Test o (fun x => 0 < x) e ↔ ¬ODE.LS f) := by
  obtain ⟨V,c,q⟩ := all_orders hJ h.field
  refine ⟨⟨fun ht => ?_,fun hL => h.complete (lt_irrefl _) q ((q.signs hf hr).1.mp hL)⟩,
    ⟨fun ht => ?_,fun hL => h.complete (lt_irrefl _) q ((q.signs hf hr).2.mp hL)⟩⟩
  · obtain ⟨_,_,v,hv⟩ := h.sound hJ ht
    exact (v.signs hf hr).1.mpr hv
  · obtain ⟨_,_,v,hv⟩ := h.sound hJ ht
    exact (v.signs hf hr).2.mpr hv

end Plane.Focal.Exact
