import Plane.SpiralSection
import Plane.ReturnPredict

/-! # Prediction of both local stability answers on the smooth focus promise

Comparisons at large radii may fail to terminate. The greatest successful
index eventually lies in the actual return interval, even if the interval
is not supplied and solutions elsewhere have finite escape times.
-/
namespace Plane.Spiral
open Set Real Filter Euler Euler.Net Scalar Scalar.Machine
open Plane.Return Plane.Return.Predictor

theorem predict_sign {L R : ℕ → ℕ → Prop} (hl : Enumerable L) (hr : Enumerable R) :
    ∃ p : ℕ → ℕ → Bool, Primrec₂ p ∧ ∀ e (A : Prop),
      (∀ᶠ j in atTop, (L e j ↔ A) ∧ (R e j ↔ ¬A)) →
      ∀ᶠ n in atTop, p e n = true ↔ A := by
  obtain ⟨I,hi,hi'⟩ := bounded_matrix (p := fun a : ℕ × ℕ => L a.1 a.2) hl
  obtain ⟨O,ho,ho'⟩ := bounded_matrix (p := fun a : ℕ × ℕ => R a.1 a.2) hr
  refine ⟨fun e n => (state I O e n).2,Primrec.snd.comp (state_pr hi ho),fun e A h => ?_⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  have h₀ : Predicate (I (e,m)) ∨ Predicate (O (e,m)) := by
    rcases Classical.em A with h|h
    · exact Or.inl ((hi' (e,m)).mp ((hm _ le_rfl).1.mpr h))
    · exact Or.inr ((ho' (e,m)).mp ((hm _ le_rfl).2.mpr h))
  have hs (s : ℕ) : m < (state I O e s).1 → ((state I O e s).2 = true ↔ A) := by
    induction s with
    | zero => simp [state]
    | succ s ih =>
      rw [Predictor.step]
      simp only [Predictor.update]
      split_ifs with hj h₁ h₂
      · intro h'
        have hh := (hm s.unpair.1 (Nat.le_of_lt_succ h')).1.mp
          ((hi' _).mpr (boundedTrace_sound h₁))
        simp [hh]
      · intro h'
        have hh := (hm s.unpair.1 (Nat.le_of_lt_succ h')).2.mp
          ((ho' _).mpr (boundedTrace_sound h₂))
        simp [hh]
      · exact ih
      · exact ih
  exact (covers h₀).mono hs

variable {F : Pt → Pt}

noncomputable def flow (h : Angular F) := LocalFlow.evolution_lip h.lip h.zero

def Focus (h : Angular F) : Prop := Near fun r => P (flow h) r ≠ r

theorem alternatives (h : Angular F) (hp : Focus h) :
    Near fun r => (flow h).live (axis r) (2*π) ∧
      (P (flow h) r < r ↔ ODE.LAS F) ∧ (r < P (flow h) r ↔ ¬ODE.LAS F) ∧
      (ODE.LS F ↔ ODE.LAS F) := by
  have hd : Traces (flow h) F := fun _ _ _ hl => LocalFlow.solves_lip h.lip hl
  have hu := LocalFlow.reverses_lip h.lip h.zero
  obtain ⟨a,⟨s⟩⟩ := section_exists h hd hu
  have hr := LocalFlow.realizes_lip h.lip h.zero
  have H₁ : ODE.LAS F ↔ Near (fun r => P (flow h) r < r) := hr.las.symm.trans s.asymptotic
  have H₂ : ODE.LS F ↔ Often (fun r => P (flow h) r ≤ r) := hr.ls.symm.trans s.stability
  obtain ⟨δ,hδ,hv⟩ := (flow h).small_for_finite_time (2*π) one_pos
  have hl : Near fun r => (flow h).live (axis r) (2*π) :=
    ⟨δ,hδ,fun r h₁ => (hv _ (by rw [axis_norm h₁.1.le]; exact h₁.2) _
      (right_mem_Icc.mpr two_pi_pos.le)).1⟩
  rcases s.germ.dichotomy hp with h'|h'
  · have ha := H₁.mpr h'
    obtain ⟨r,hr',hh⟩ := hl.and h'
    refine ⟨r,hr',fun x hx => ⟨(hh x hx).1,?_⟩⟩
    simp [ha,ha.1,(hh x hx).2,not_lt_of_ge (hh x hx).2.le]
  · have hs : ¬ ODE.LS F := by
      obtain ⟨r,hr',hh⟩ := h'
      intro hi
      obtain ⟨x,hx,hx'⟩ := H₂.mp hi r hr'
      exact not_lt_of_ge hx' (hh x hx)
    have ha : ¬ ODE.LAS F := fun ht => hs ht.1
    obtain ⟨r,hr',hh⟩ := hl.and h'
    refine ⟨r,hr',fun x hx => ⟨(hh x hx).1,?_⟩⟩
    simp [hs,ha,(hh x hx).2,not_lt_of_ge (hh x hx).2.le]

theorem upper {X : ℕ → Pt → Pt} {D : ℕ → Prop} {o : Oracle}
    (ha : ∀ e, D e → Angular (X e)) (hv : ∀ e, D e → Accurate o e (X e))
    (h : ∀ e, ∀ he : D e, Focus (ha e he)) :
    ∃ p : ℕ → ℕ → Bool, Primrec₂ p ∧ ∀ e, D e →
      ∀ᶠ n in atTop, (p e n = true ↔ ODE.LAS (X e)) ∧ (p e n = true ↔ ODE.LS (X e)) := by
  classical
  let zero := LocalFlow.evolution_lip (F := fun _ : Pt => (0:Pt))
    (show ContDiff ℝ 1 (fun _ : Pt => (0:Pt)) from contDiff_const).locallyLipschitz rfl
  let f e := if he : D e then flow (ha e he) else zero
  have hh (e : ℕ) (he : D e) : f e = flow (ha e he) := by simp [f,he]
  have hf (e : ℕ) (he : D e) : Traces (f e) (X e) := by
    rw [hh e he]
    exact fun _ _ _ hl => LocalFlow.solves_lip (ha e he).lip hl
  obtain ⟨L,R,hl,hr,hs⟩ := turn_tests hv hf
  obtain ⟨p,hp,hp'⟩ := predict_sign hl hr
  refine ⟨p,hp,fun e he => ?_⟩
  obtain ⟨δ,hδ,hx⟩ := alternatives (ha e he) (h e he)
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  have hm' : ODE.LS (X e) ↔ ODE.LAS (X e) := (hx _ ⟨by positivity,hm⟩).2.2.2
  have ht : ∀ᶠ j in atTop, (L e j ↔ ODE.LAS (X e)) ∧ (R e j ↔ ¬ODE.LAS (X e)) := by
    filter_upwards [eventually_ge_atTop m] with j hj
    have hj' : (1:ℝ)/(j+1) < δ := lt_of_le_of_lt (by gcongr) hm
    obtain ⟨hl',h₁,h₂,_⟩ := hx _ ⟨by positivity,hj'⟩
    have hj'' := hs e he j
    rw [hh e he] at hj''
    exact ⟨hj''.1.trans ((and_iff_right hl').trans h₁),
      hj''.2.trans ((and_iff_right hl').trans h₂)⟩
  exact (hp' _ _ ht).mono (fun _ h' => ⟨h',h'.trans hm'.symm⟩)

end Plane.Spiral
