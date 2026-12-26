import Plane.FoliateDefs
import Plane.BlowupLiftSigns
import Plane.BlowupLiftNonoscillation

/-!
# Lifting and projecting signed sectors at a regular or singular point

The multiplier on a lifted arc need not be integrable near the endpoint.
Keeping its sign in the test allows the same step at regular points and
singular points. Only the initial characteristic requires a change to
unbounded original time.
-/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries Resolve Filter Topology BlowupLift
open BlowupJet (sign sign_ne orientation)
open Escape (coords)

def complexify (F : Pt → Pt) := coords.symm ∘ F ∘ coords

@[simp] theorem point_complexify (F : Pt → Pt) : pointField (complexify F) = F := by
  funext z
  simp [pointField,complexify]

@[simp] theorem complexify_point (F : ℂ → ℂ) : complexify (pointField F) = F := by
  funext z
  simp [pointField,complexify]

variable {F G : Pt → Pt} {A : Jet} {s : Bool} {c : ℝ} {m : ℕ}

theorem named (hf : Expansion A F) : Named A (complexify F) := by
  rw [BlowupLift.Named,point_complexify]
  exact hf

theorem Step.divided (h : Step A F s c m G) :
    Divided ⟨s,c⟩ m (complexify F) (complexify G) := by
  have ht : Tendsto coords (𝓝 (0:ℂ)) (𝓝 (0:Pt)) :=
    by simpa using coords.continuous.continuousAt.tendsto (x := (0:ℂ))
  filter_upwards [ht.eventually h.factor] with w hw
  apply coords.injective
  rw [Chart.coords_adj,point_complexify,map_smul]
  simpa [complexify] using hw

def Incoming (F : Pt → Pt) (r : ℝ) (P : ℂ → Prop) :=
  ∃ z a, Arc (complexify F) z a ∧ Directed z ∧
    ∀ᶠ t in atTop, 0 < r * a t ∧ P (z t)

variable {r : ℝ} {P : ℂ → Prop}

theorem incoming_iff (hf : Expansion A F) (hz : F 0 = 0) :
    Characteristic (complexify F) ↔ Incoming F 1 (fun _ => True) := by
  rw [characteristic_iff (named hf).analytic (by simp [complexify,hz])]
  simp [Incoming]

def projected (s : Bool) (c : ℝ) (b : Bool) (P : ℂ → Prop) (w : ℂ) :=
  0 < sign b * w.re ∧ P (Chart.project ⟨s,c⟩ w)

theorem Step.down (h : Step A F s c m G)
    {z : ℝ → ℂ} {a : ℝ → ℝ} (hz : Arc (complexify F) z a) (hp : Chart.Meets ⟨s,c⟩ z)
    (hr : ∀ᶠ t in atTop, 0 < r * a t ∧ P (z t)) :
    ∃ b, Incoming G (r * orientation s b m) (projected s c b P) := by
  let p := Chart.mk s c
  have hg := hz.divide hp h.divided (named h.expansion).analytic
  have hx : ∃ b, ∀ᶠ t in atTop, 0 < sign b * (p.lift (z t)).re := by
    rcases strict hg.cont_re hp.1 with hu|hu
    · exact ⟨false,by simpa [sign,p,Function.comp_def] using hu⟩
    exact ⟨true,by simpa [sign,p,Function.comp_def] using hu⟩
  obtain ⟨b,hb⟩ := hx
  refine ⟨b,_,_,hg,hg.direction hp.1,?_⟩
  filter_upwards [hb,hr,hp.1] with t ht hu hn
  refine ⟨?_,ht,?_⟩
  · have hv : 0 < orientation s b m * ((p.lift (z t)).re^m / p.det (p.lift (z t))) := by
      have hv := oriented_speed ht p m
      have ho : orientation s b m * orientation s b m = 1 := by
        rw [← sq,orientation,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]; cases s <;> cases b <;> simp [sign]
      have hv' := inv_pos.mpr hv
      rw [mul_inv,inv_div] at hv'
      have he : (orientation s b m)⁻¹ = orientation s b m := inv_eq_of_mul_eq_one_right ho
      rwa [show p.swap = s from rfl,he] at hv'
    simpa [dividedWeight,Chart.weight,p,div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm]
      using mul_pos hu.1 hv
  change P (p.project (p.lift (z t)))
  rw [p.project_lift hn]
  exact hu.2

theorem Step.up (h : Step A F s c m G) (hf : Expansion A F) {b : Bool}
    (hg : Incoming G (r * orientation s b m) (projected s c b P)) : Incoming F r P := by
  obtain ⟨z,a,hz,_,hb⟩ := hg
  have hn : ∀ᶠ t in atTop, (z t).re ≠ 0 :=
    hb.mono fun _ ht => right_ne_zero_of_mul ht.2.1.ne'
  refine ⟨_,_,hz.project (named hf).analytic h.divided hn,
    Chart.project_direction ⟨s,c⟩ hz.limit hz.cont hn,?_⟩
  filter_upwards [hb] with t ht
  refine ⟨?_,ht.2.2⟩
  have hp := oriented_speed ht.2.1 ⟨s,c⟩ m
  have ho : orientation s b m * orientation s b m = 1 := by
    rw [← sq,orientation,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]; cases s <;> cases b <;> simp [sign]
  have hv := mul_pos ht.1 hp
  change 0 < r * orientation s b m * a t *
    (orientation s b m * (Chart.det ⟨s,c⟩ (z t) / (z t).re ^ m)) at hv
  unfold projectWeight
  convert hv using 1
  rw [← one_mul (r * _),← ho]
  ring

theorem incoming_step {n : Bool → ℝ → ℕ} {H : Bool → ℝ → Pt → Pt}
    (hf : Expansion A F) (hs : ∀ s c, Step A F s c (n s c) (H s c)) :
    Incoming F r P ↔ ∃ s c, (s = true → c = 0) ∧ ∃ b,
      Incoming (H s c) (r * orientation s b (n s c)) (projected s c b P) := by
  constructor
  · rintro ⟨z,a,hz,hd,hr⟩
    obtain ⟨⟨s,c⟩,hp,hc⟩ := hz.canonical hd
    exact ⟨s,c,hc,(hs s c).down hz hp hr⟩
  rintro ⟨s,c,_,b,hb⟩
  exact (hs s c).up hf hb

end Plane.Foliate
