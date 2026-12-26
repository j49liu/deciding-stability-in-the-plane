import Plane.WindingIndex
import Plane.ChordOrder

/-!
# A periodic orbit meets a positive transverse segment at most twice

Cut the orbit at a crossing and use the ordering of simple arcs. A
second cut just one crossing later gives a cyclic permutation. Three
distinct coordinates cannot be ordered in both permutations.
-/
noncomputable section
namespace Plane.Passage
open Plane.Transverse Plane.Evolution Set Filter Topology

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {x z : ℂ} {T : ℝ}

private def clock (T s : ℝ) := T*s/(1+s)

private theorem repr_time (_hT : 0 < T) (v : ℝ) (hv : v ∈ Ico 0 T) :
    ∃ t, 0 ≤ t ∧ clock T t = v := by
  have hp := sub_pos.mpr hv.2
  refine ⟨v/(T-v),div_nonneg hv.1 hp.le,?_⟩
  have hu : 0 < 1+v/(T-v) := add_pos_of_pos_of_nonneg one_pos (div_nonneg hv.1 hp.le)
  unfold clock
  rw [div_eq_iff hu.ne']
  field_simp
  ring

private theorem time_mono (hT : 0 < T) {s t : ℝ} (hs : -1 < s) (_ht : -1 < t)
    (h : s < t) : clock T s < clock T t := by
  unfold clock
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_lt_mul_of_pos_left h hT]

private theorem monotone_arc (C : Chart F z) (hd : f.Solves F) (hf : f.ForwardComplete)
    (hT : 0 < T) (hi : ∀ t, 0 ≤ t → ∀ u ∈ Ioo 0 T, f.run x (t+u) ≠ f.run x t)
    {w u v : ℝ} (hw : 0 ≤ w) (hu : w < u) (hv : u < v) (h : v < w+T)
    (h₁ : f.run x w ∈ C.carrier) (h₂ : f.run x u ∈ C.carrier) (h₃ : f.run x v ∈ C.carrier) :
    (C.X (f.run x w) ≤ C.X (f.run x u) ∧ C.X (f.run x u) ≤ C.X (f.run x v)) ∨
    (C.X (f.run x v) ≤ C.X (f.run x u) ∧ C.X (f.run x u) ≤ C.X (f.run x w)) := by
  let q (s : ℝ) := w + clock T s
  let γ := fun s => C.φ (f.run x (q s))
  have hr (s : ℝ) (hs : 0 ≤ s) : q s ∈ Ico w (w+T) := by
    unfold q clock
    exact ⟨le_add_of_nonneg_right (by positivity),add_lt_add_right
      ((div_lt_iff₀ (by positivity)).mpr (by linarith)) _⟩
  have hm (s t : ℝ) (hs : -1 < s) (ht : -1 < t) (h : s < t) : q s < q t :=
    add_lt_add_right (time_mono hT hs ht h) _
  have hq (s : ℝ) (hs : 0 ≤ s) : ContinuousAt q s := by
    unfold q clock
    fun_prop (disch := positivity)
  have hc : ContinuousOn γ (Ici 0) := by
    intro s hs
    have hc' : ContinuousAt (f.run x) (q s) :=
      (hd x _ (hw.trans (hr _ hs).1) (hf _ _ (hw.trans (hr _ hs).1))).continuousAt
    exact (C.cont.continuousAt.comp (hc'.comp (hq _ hs))).continuousWithinAt
  have ne (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s < t) : γ t ≠ γ s := by
    intro he
    have hq' := hm s t (by linarith) (by linarith) hst
    have hv' := hi (q s) (hw.trans (hr _ hs).1) (q t - q s)
      ⟨by linarith,by linarith [(hr _ hs).1,(hr _ ht).2]⟩
    rw [add_sub_cancel] at hv'
    exact hv' (C.inj he)
  have hinj : InjOn γ (Ici 0) := by
    intro s hs t ht he
    exact le_antisymm (le_of_not_gt fun h' => ne t s ht hs h' he)
      (le_of_not_gt fun h' => ne s t hs ht h' he.symm)
  have hp : Positive γ C.a C.b := by
    rintro s ⟨hs,hs'⟩
    have htr := C.transverse hd hf x _ (hw.trans (hr s hs).1) hs'
    filter_upwards [(hq _ hs).eventually htr,lt_mem_nhds (by linarith : -1 < s)] with t ht ht'
    exact ⟨fun h' => ht.1 (hm _ _ ht' (by linarith) h'),
      fun h' => ht.2 (hm _ _ (by linarith) ht' h')⟩
  obtain ⟨j,hj,hj'⟩ := repr_time hT (u-w) ⟨by linarith,by linarith⟩
  obtain ⟨k,hk,hk'⟩ := repr_time hT (v-w) ⟨by linarith,by linarith⟩
  have h₀ : q 0 = w := by simp [q,clock]
  have hj₀ : q j = u := by simp [q,hj']
  have hk₀ : q k = v := by simp [q,hk']
  have hjk : j ≤ k := le_of_not_gt fun h' => by
    linarith [hm k j (by linarith) (by linarith) h']
  have h₁' : 0 ∈ crossings γ C.a C.b := ⟨le_rfl,by unfold γ;rw [h₀];exact h₁⟩
  have h₂' : j ∈ crossings γ C.a C.b := ⟨hj,by unfold γ;rw [hj₀];exact h₂⟩
  have h₃' : k ∈ crossings γ C.a C.b := ⟨hk,by unfold γ;rw [hk₀];exact h₃⟩
  rw [← h₀,← hj₀,← hk₀]
  exact (crossing_order _ _ _ C.span hc hinj hp).imp
    (fun h' => ⟨h' h₁' h₂' hj,h' h₂' h₃' hjk⟩)
    (fun h' => ⟨h' h₂' h₃' hjk,h' h₁' h₂' hj⟩)


private theorem reduce (hf : f.ForwardComplete) (hT : 0 < T) (he : f.run x T = x)
    {s : ℝ} (hs : 0 ≤ s) : ∃ t ∈ Ico 0 T, f.run x t = f.run x s := by
  let n := ⌊s/T⌋₊
  have hu : (n:ℝ)*T ≤ s := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg hs hT.le))
  have hv : s < ((n:ℝ)+1)*T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
  refine ⟨s-n*T,⟨by linarith,by linarith⟩,?_⟩
  have hp (m : ℕ) : f.run x (m*T) = x := by
    induction m with
    | zero => simp [f.start]
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,
        f.evolve _ _ _ (by positivity) hT.le (hf _ _ (by positivity)),ih,he]
  have h := f.evolve x (n*T) (s-n*T) (by positivity) (sub_nonneg.mpr hu)
    (hf _ _ (add_nonneg (by positivity) (sub_nonneg.mpr hu)))
  rw [add_sub_cancel,hp] at h
  exact h.symm

theorem two_hits (C : Chart F z) (hd : f.Solves F) (hf : f.ForwardComplete)
    (hr : f.Reverses b) (hn : F x ≠ 0) (hp : f.Returns x) (hx : x ∈ C.carrier)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : f.run x s ∈ C.carrier) (hb : f.run x t ∈ C.carrier) :
    x = f.run x s ∨ x = f.run x t ∨ f.run x s = f.run x t := by
  obtain ⟨T,hT,he,hi⟩ := Winding.least_period hr (hf _) hd hn hp
  obtain ⟨u,hu,hu'⟩ := reduce hf hT he hs
  obtain ⟨v,hv,hv'⟩ := reduce hf hT he ht
  rw [← hu'] at ha ⊢
  rw [← hv'] at hb ⊢
  have eq (y w : ℂ) (hy : y ∈ C.carrier) (hw : w ∈ C.carrier) (h : C.X y = C.X w) :
      y = w := C.inj (Complex.ext h (hy.1.trans hw.1.symm))
  have key (u v : ℝ) (hu : 0 < u) (huv : u < v) (hv : v < T)
      (ha : f.run x u ∈ C.carrier) (hb : f.run x v ∈ C.carrier) :
      x = f.run x u ∨ x = f.run x v ∨ f.run x u = f.run x v := by
    have h₁ := monotone_arc C hd hf hT hi le_rfl hu huv (by linarith)
      (by rwa [f.start]) ha hb
    have h₂ := monotone_arc C hd hf hT hi hu.le huv hv (by linarith) ha hb (by rwa [he])
    rw [f.start] at h₁
    rw [he] at h₂
    rcases h₁ with ⟨h,h'⟩|⟨h,h'⟩ <;> rcases h₂ with ⟨g,g'⟩|⟨g,g'⟩
    · exact .inl (eq _ _ hx ha (by linarith))
    · exact .inr (.inr (eq _ _ ha hb (by linarith)))
    · exact .inr (.inr (eq _ _ ha hb (by linarith)))
    · exact .inl (eq _ _ hx ha (by linarith))
  rcases hu.1.eq_or_lt with hu₀|hu₀
  · left;rw [← hu₀,f.start]
  rcases hv.1.eq_or_lt with hv₀|hv₀
  · right;left;rw [← hv₀,f.start]
  rcases lt_trichotomy u v with h|h|h
  · exact key u v hu₀ h hv.2 ha hb
  · exact .inr (.inr (by rw [h]))
  · have hk := key v u hv₀ h hu.2 hb ha
    exact hk.elim (fun he' => .inr (.inl he')) (fun h' =>
      h'.elim Or.inl (fun he' => .inr (.inr he'.symm)))

end Plane.Passage
