import Plane.BlowupLiftStep

/-! # Lifting and projecting through finite chains of centers -/
noncomputable section
namespace Plane.BlowupLift
open Filter Set Topology

variable {z q : ℝ → ℂ} {F : ℂ → ℂ} {a : ℝ → ℝ} {p : Chart}

theorem Chart.Meets.unique {s : Bool} {c d : ℝ} (hc : (Chart.mk s c).Meets z)
    (hd : (Chart.mk s d).Meets z) : c = d := by
  have h (b : ℝ) (hb : (Chart.mk s b).Meets z) :
      Tendsto (fun t => (orient s (z t)).im / (orient s (z t)).re) atTop (𝓝 b) := by
    have hh : Tendsto (fun t => (orient s (z t)).im / (orient s (z t)).re - b)
        atTop (𝓝 0) := Complex.continuous_im.continuousAt.tendsto.comp hb.2
    simpa using hh.add_const b
  exact tendsto_nhds_unique (h c hc) (h d hd)

theorem Chart.project_direction (p : Chart) (ht : Tendsto q atTop (𝓝 0))
    (hc : ∀ᶠ t in atTop, ContinuousAt q t)
    (hn : ∀ᶠ t in atTop, (q t).re ≠ 0) : Directed (p.project ∘ q) := by
  let v (w : ℂ) := orient p.swap (Complex.mk 1 (w.im + p.center))
  have hv : ContinuousAt v 0 := (analytic_orient _ _).continuousAt.comp
    (analytic_pair analyticAt_const ((Complex.imCLM.analyticAt _).add analyticAt_const)).continuousAt
  have h0 : v 0 ≠ 0 :=
    (orient_ne ..).mpr fun he => one_ne_zero (congrArg Complex.re he)
  have hd : Tendsto (fun t => NormedSpace.normalize (v (q t))) atTop
      (𝓝 (NormedSpace.normalize (v 0))) :=
    ((hv.norm.inv₀ (norm_ne_zero_iff.mpr h0)).smul hv).tendsto.comp ht
  have he (w : ℂ) : p.project w = w.re • v w := by
    unfold project v
    rw [← orient_smul]
    congr 1
    apply Complex.ext <;> simp [horizontal]
  rcases strict (u := fun t => (q t).re)
      (hc.mono fun _ h => Complex.continuous_re.continuousAt.comp h) hn with hp|hp
  · refine ⟨_,NormedSpace.norm_normalize h0,hd.congr' ?_⟩
    filter_upwards [hp] with t h
    rw [Function.comp_apply,he,NormedSpace.normalize_smul_of_pos h]
  · refine ⟨_,(norm_neg _).trans (NormedSpace.norm_normalize h0),hd.neg.congr' ?_⟩
    filter_upwards [hp] with t h
    rw [Function.comp_apply,he,NormedSpace.normalize_smul_of_neg h]

theorem Arc.directed_of_meets (h : Arc F z a) (hp : p.Meets z) : Directed z := by
  obtain ⟨w,hw,hd⟩ := p.project_direction hp.2 (h.transform hp).cont hp.1
  exact ⟨w,hw,hd.congr' (hp.projection.mono fun _ h => congrArg NormedSpace.normalize h)⟩

namespace Chain

/-- The first chart in the list blows up the original singular point. -/
def Meets : List Chart → (ℝ → ℂ) → Prop
  | [], _ => True
  | p::l, z => p.Meets z ∧ Meets l (p.lift ∘ z)

def project : List Chart → ℂ → ℂ
  | [] => id
  | p::l => p.project ∘ project l

def lift : List Chart → ℂ → ℂ
  | [] => id
  | p::l => lift l ∘ p.lift

theorem projection {l : List Chart} (h : Meets l z) :
    (project l ∘ lift l ∘ z) =ᶠ[atTop] z := by
  induction l generalizing z with
  | nil => exact EventuallyEq.rfl
  | cons p l ih =>
    have hh := ih h.2
    filter_upwards [hh,h.1.projection] with t ht he
    exact (congrArg p.project ht).trans he

theorem exists_lift (h : Arc F z a) (hd : Directed z) (n : ℕ) :
    ∃ l : List Chart, l.length = n ∧ Meets l z := by
  induction n generalizing F z a with
  | zero => exact ⟨[],rfl,trivial⟩
  | succ n ih =>
    obtain ⟨p,hp,hq,hq'⟩ := h.step hd
    obtain ⟨l,hl,hm⟩ := ih hq hq'
    exact ⟨p::l,by simp [hl],hp,hm⟩

theorem directed_iff (h : Arc F z a) {n : ℕ} (hn : 0 < n) :
    Directed z ↔ ∃ l : List Chart, l.length = n ∧ Meets l z := by
  refine ⟨fun hd => exists_lift h hd n,?_⟩
  rintro ⟨_|⟨p,l⟩,hl,hm⟩
  · simp at hl; omega
  exact h.directed_of_meets hm.1

theorem transform (h : Arc F z a) (hd : Directed z) {l : List Chart} (hm : Meets l z) :
    Directed (lift l ∘ z) ∧ ∃ G b, Arc G (lift l ∘ z) b := by
  induction l generalizing F z a with
  | nil => exact ⟨hd,F,a,h⟩
  | cons p l ih =>
    have ht := h.transform hm.1
    exact ih ht (ht.direction hm.1.1) hm.2

end Chain
end Plane.BlowupLift
