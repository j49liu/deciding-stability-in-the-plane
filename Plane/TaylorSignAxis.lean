import Plane.TaylorSignDefs
import Plane.FoliateSignLeading

/-! # Reading both one-sided signs from the horizontal Taylor series -/

noncomputable section
namespace Plane.Foliate.TaylorSign
open Euler.Net Filter Topology AlgebraicSeries
open BlowupJet (machine sign sign_ne)
open Resolve (Jet Expansion)
open Isolates.Level (read)

variable {e : ℕ} {A : Jet} {F : Pt → Pt} {s t : Bool}

private theorem horizontal_deriv (hf : Expansion A F) (n : ℕ) :
    iteratedDeriv n (fun x => F ![x,0] 0) 0 = (n.factorial:ℝ) * A (n,0) 0 := by
  have hd := Chain.ray_deriv hf 0 0 n
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))] at hd
  · simpa [Chain.ray] using hd
  intro j _ hj
  simp [zero_pow hj]

private theorem horizontal_analytic (hf : Expansion A F) :
    AnalyticAt ℝ (fun x => F ![x,0] 0) 0 := by
  simpa [Chain.ray] using (Chain.ray_series hf 0 0).analyticAt

private theorem exact_read (he : Coefficients machine e A)
    {n : ℕ} {c : Isolates.Coeff} (hc : machine e n 0 c) :
    read c.1 = A (n,0) 0 := congrFun (he.exactCoeff _ _ _ hc) 0

private theorem axis_zero (he : Coefficients machine e A) (hf : Expansion A F)
    (hz : ¬ Nonzero e) : ∀ᶠ x in 𝓝 (0:ℝ), F ![x,0] 0 = 0 := by
  apply (Branch.jet_zero (horizontal_analytic hf)).mp
  apply PowerSeries.ext
  intro n
  obtain ⟨c,hc⟩ := he.get n 0
  have h₀ : read c.1 = 0 := by_contra fun hn => hz ⟨n,c,hc,hn⟩
  rw [Branch.jet_coeff,horizontal_deriv hf,← exact_read he hc,h₀,mul_zero,zero_div,map_zero]

private theorem axis_signed (he : Coefficients machine e A) (hf : Expansion A F)
    (hs : Signed e s t) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < sign t * F ![sign s * x,0] 0 := by
  obtain ⟨n,hl,c,hc,ht⟩ := hs
  let f := fun x => F ![x,0] 0
  let g := fun x => f (sign s * x)
  have hg : AnalyticAt ℝ g 0 :=
    (horizontal_analytic hf).comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero (sign s))
  have hd (j : ℕ) (b : Isolates.Coeff) (hb : machine e j 0 b) :
      iteratedDeriv j g 0 = (j.factorial:ℝ) * (sign s ^ j * read b.1) := by
    have hu : iteratedDeriv j g 0 = sign s ^ j * iteratedDeriv j f 0 := by
      simpa only [add_zero,mul_zero] using Resolve.shifted_deriv f (sign s) 0 0 j
    rw [hu,exact_read he hb]
    unfold f
    rw [horizontal_deriv hf,mul_left_comm]
  apply (Sign.positive_iff hg (sign_ne t)).mpr
  refine ⟨n,fun j hj => ?_,?_⟩
  · obtain ⟨b,hb,h₀⟩ := hl j hj
    rw [hd _ _ hb,h₀,mul_zero,mul_zero]
  rwa [hd _ _ hc,Sign.factorial_pos_iff]

private theorem options (he : Coefficients machine e A) (s : Bool) :
    ¬ Nonzero e ∨ Signed e s false ∨ Signed e s true := by
  classical
  by_cases hz : Nonzero e
  · right
    unfold Nonzero at hz
    let n := Nat.find hz
    obtain ⟨c,hc,hc'⟩ := Nat.find_spec hz
    have hl (j : ℕ) (hj : j < n) : ∃ b, machine e j 0 b ∧ read b.1 = 0 := by
      obtain ⟨b,hb⟩ := he.get j 0
      exact ⟨b,hb,by_contra fun hn => Nat.find_min hz hj ⟨b,hb,hn⟩⟩
    rcases lt_or_gt_of_ne (mul_ne_zero (pow_ne_zero n (sign_ne s)) hc') with hneg|hpos
    · exact .inr ⟨n,hl,c,hc,by rwa [show sign true = -1 from rfl,neg_one_mul,neg_pos]⟩
    exact .inl ⟨n,hl,c,hc,by rwa [show sign false = 1 from rfl,one_mul]⟩
  exact .inl hz

theorem scale_near (s : Bool) : Tendsto (fun x : ℝ => sign s * x) (𝓝[>] 0) (𝓝 0) := by
  simpa using tendsto_const_nhds.mul
    (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds) (a := sign s)

theorem axis_atom (he : Coefficients machine e A) (hf : Expansion A F) (s b : Bool) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), (Atom e s b ↔
      if b then 0 < F ![sign s * x,0] 0 else F ![sign s * x,0] 0 = 0) := by
  have hz : ∀ᶠ x in 𝓝[>] (0:ℝ), ¬ Nonzero e → F ![sign s * x,0] 0 = 0 := by
    by_cases h : Nonzero e
    · exact .of_forall fun _ hh => (hh h).elim
    exact ((scale_near s).eventually (axis_zero he hf h)).mono fun _ h _ => h
  have hu (t : Bool) : ∀ᶠ x in 𝓝[>] (0:ℝ),
      Signed e s t → 0 < sign t * F ![sign s * x,0] 0 := by
    by_cases h : Signed e s t
    · exact (axis_signed he hf h).mono fun _ h _ => h
    exact .of_forall fun _ hh => (h hh).elim
  filter_upwards [hz,hu false,hu true] with x h₀ hp hn
  simp only [sign,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,neg_pos] at hp hn
  cases b
  · refine ⟨h₀,fun hx => ?_⟩
    exact (options he s).resolve_right fun hh =>
      hh.elim (fun h => (hp h).ne' hx) (fun h => (hn h).ne hx)
  refine ⟨hp,fun hx => ?_⟩
  change 0 < F ![sign s * x,0] 0 at hx
  exact ((options he s).resolve_left fun h => hx.ne' (h₀ h)).resolve_right fun h =>
    (hn h).not_ge hx.le

end Plane.Foliate.TaylorSign
