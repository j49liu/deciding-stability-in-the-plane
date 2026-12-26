import Plane.ChooseRayDisk

/-! # Orienting the section by a reflection of the plane -/
noncomputable section
namespace Plane.ChooseRay
open Evolution Monodromy Set Filter Topology
open scoped ComplexConjugate

def mirror (s : Bool) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  if s then LinearIsometryEquiv.refl ℝ ℂ else Complex.conjLIE

@[simp] theorem mirror_mirror (s : Bool) (x : ℂ) : mirror s (mirror s x) = x := by
  cases s
  · exact star_star x
  · rfl

@[simp] theorem mirror_real (s : Bool) (x : ℝ) : mirror s (x:ℂ) = (x:ℂ) := by
  cases s
  · exact Complex.conj_ofReal _
  · rfl

@[simp] theorem mirror_im (s : Bool) (x : ℂ) : (mirror s x).im = orient s x.im := by
  cases s <;> rfl

def field (s : Bool) (F : ℂ → ℂ) (z : ℂ) := mirror s (F (mirror s z))

@[simp] theorem field_neg (s : Bool) (F : ℂ → ℂ) : field s (-F) = -field s F := by
  funext z
  simp [field]

def turn (s : Bool) (f : Evolution ℂ) : Evolution ℂ where
  run x t := mirror s (f.run (mirror s x) t)
  live x t := f.live (mirror s x) t
  initial x := f.initial _
  start x := by simp [f.start]
  origin t ht := by simpa using f.origin t ht
  fixed t ht := by simp [f.fixed _ ht]
  domain := f.domain.preimage (((mirror s).continuous.comp continuous_fst).prodMk continuous_snd)
  continuous := (mirror s).continuous.comp_continuousOn (f.continuous.comp
    ((((mirror s).continuous.comp continuous_fst).prodMk continuous_snd).continuousOn)
    (fun _ h => h))
  existence x u t hu ht := by simp [f.existence _ _ _ hu ht]
  evolve x u t hu ht hl := by simp [f.evolve _ _ _ hu ht hl]
  continuation x R hb := f.continuation _ R (fun t ht hl => by simpa using hb t ht hl)

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {n : ℕ} {s : Bool} {R : ℝ}

theorem turn_solves (s : Bool) (h : f.Solves F) : (turn s f).Solves (field s F) := by
  intro x t ht hl
  simp only [field,turn,mirror_mirror]
  exact (mirror s).hasFDerivAt.comp_hasDerivAt t (h _ t ht hl)

theorem turn_reverse (s : Bool) (h : f.Reverses b) : (turn s f).Reverses (turn s b) := by
  constructor
  · intro x t ht hl
    obtain ⟨ha,hb⟩ := h.forward _ t ht hl
    simp only [turn,mirror_mirror,ha,hb,and_self]
  intro x t ht hl
  obtain ⟨ha,hb⟩ := h.backward _ t ht hl
  simp only [turn,mirror_mirror,ha,hb,and_self]

theorem turn_ls (s : Bool) (f : Evolution ℂ) : (turn s f).LS ↔ f.LS := by
  simp only [LS,turn,LinearIsometryEquiv.norm_map]
  constructor <;> intro h ε hε <;> obtain ⟨δ,hδ,h⟩ := h ε hε <;>
    refine ⟨δ,hδ,fun x hx => ?_⟩ <;> simpa using h (mirror s x) (by simpa using hx)

theorem turn_attracted (s : Bool) (f : Evolution ℂ) (x : ℂ) :
    (turn s f).Attracted x ↔ f.Attracted (mirror s x) := by
  constructor
  · rintro ⟨hl,h⟩
    refine ⟨hl,?_⟩
    simpa [turn,Function.comp_def] using (mirror s).continuous.continuousAt.tendsto.comp h
  · rintro ⟨hl,h⟩
    refine ⟨hl,?_⟩
    simpa [turn,Function.comp_def] using (mirror s).continuous.continuousAt.tendsto.comp h

theorem turn_las (s : Bool) (f : Evolution ℂ) : (turn s f).LAS ↔ f.LAS := by
  simp only [LAS,turn_ls,turn_attracted]
  refine and_congr_right (fun _ => ?_)
  constructor <;> rintro ⟨δ,hδ,h⟩ <;>
    refine ⟨δ,hδ,fun x hx => ?_⟩ <;> simpa using h (mirror s x) (by simpa using hx)

theorem turn_absent (s : Bool) (h : NoDirection f) : NoDirection (turn s f) := by
  rintro x hx ha ⟨w,hw,ht⟩
  apply h _ ((map_ne_zero_iff _ (mirror s).injective).mpr hx)
    ((turn_attracted _ _ _).mp ha) ⟨mirror s w,by simpa using hw,?_⟩
  unfold Directions
  simpa only [turn,Directions,Function.comp_def,LinearIsometryEquiv.map_smul,
    LinearIsometryEquiv.norm_map,mirror_mirror] using (mirror s).continuous.continuousAt.tendsto.comp ht

theorem speed (s : Bool) (F : ℂ → ℂ) (r : ℝ) :
    Cycle.speed (field s F) 1 (Slit.pt 1 r) =
      orient s (Cycle.speed F 1 (Slit.pt 1 r)) := by
  simp [field,Cycle.speed,Slit.pt]

theorem field_analyticAt (s : Bool) {x : ℂ} (ha : AnalyticAt ℝ F (mirror s x)) :
    AnalyticAt ℝ (field s F) x :=
  ((mirror s).analyticAt _).comp (ha.comp ((mirror s).analyticAt _))

theorem turn_disk (s : Bool) (h : Disk f b F 1 R) :
    Disk (turn s f) (turn s b) (field s F) 1 R := by
  refine ⟨turn_reverse s h.reverse,turn_solves s h.solves,
    (mirror s).continuous.comp (h.continuous.comp (mirror s).continuous),?_,?_,
    norm_one,?_,turn_absent s h.absent⟩
  · have ha : AnalyticAt ℝ F (mirror s 0) := by simpa using h.analytic
    exact ((mirror s).analyticAt _).comp (ha.comp ((mirror s).analyticAt _))
  · intro z hz ht
    exact (map_ne_zero_iff _ (mirror s).injective).mpr (h.isolated _
      ((map_ne_zero_iff _ (mirror s).injective).mpr hz) (by simpa using ht))
  intro r hr
  rw [speed]
  cases s <;> simpa [orient] using h.regular r hr

theorem Chosen.forward' (h : Chosen f b F n s) :
    Disk (turn s f) (turn s b) (field s F) 1 (rad n) :=
  turn_disk _ h.forward

theorem Chosen.backward' (h : Chosen f b F n s) :
    Disk (turn s b) (turn s f) (-field s F) 1 (rad n) := by
  rw [← field_neg]
  exact turn_disk _ h.backward

theorem Chosen.positive (h : Chosen f b F n s) :
    ∀ r ∈ Ioc 0 (rad n), 0 < Cycle.speed (field s F) 1 (Slit.pt 1 r) := by
  intro r hr
  rw [speed]
  exact h.strict r hr

end Plane.ChooseRay
