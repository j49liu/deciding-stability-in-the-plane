import Plane.ShearRaw

/-! # The exceptional factor between the raw numerator and the divided field -/

noncomputable section
namespace Plane.Foliate.Route
open Euler.Net Chain Filter Topology
open BlowupJet (adj chart)
open Isolates.Level (read)
open Focal.Exact (algebraicNames)

theorem literal_pr : Primrec₂ literal := by
  have hl := Primrec.list_length.comp (Primrec.fst.comp (get_pr.comp
    (Primrec.fst (α := ℕ) (β := ℕ))))
  exact (Primrec.list_cons.comp
    (Primrec.list_cons.comp (Primrec.nat_add.comp .snd hl) (.const [])) (.const [])).to₂

theorem transport_pr {α : Type} [Primcodable α] {e c : α → ℕ} {p : α → Pair}
    (he : Primrec e) (hc : Primrec c) (s : Bool) (hp : Primrec p) :
    Primrec (fun z => transport (e z) (c z) s (p z)) := by
  have hx := upTwo_pr.comp (Primrec.cond (.const s) (Primrec.snd.comp hp) (Primrec.fst.comp hp))
  have hy := upTwo_pr.comp (Primrec.cond (.const s) (Primrec.fst.comp hp) (Primrec.snd.comp hp))
  have hn := upTwo_pr.comp (literal_pr.comp he (.const minusName))
  have hd := Primrec.cond (.const s) hn (.const [[]])
  have hw := Primrec.list_append.comp (upTwo_pr.comp (literal_pr.comp he hc)) (.const [[1]])
  exact (times_pr.comp hd (times_pr.comp (.const [[0]]) hx)).pair
    (times_pr.comp hd (Primrec.list_append.comp hy (times_pr.comp hn (times_pr.comp hw hx))))

theorem next_pr (s : Bool) : Primrec₂ (fun d k => next d s k) := by
  have hd := Primrec.fst (α := Data) (β := ℕ)
  have he := Primrec.fst.comp (Primrec.snd.comp hd)
  have hp := Primrec.snd.comp (Primrec.snd.comp hd)
  have hq := BlowupJet.next_pr.comp (Primrec.fst.comp hd)
    ((Primrec.const false).pair ((Primrec.const s).pair .snd))
  exact (hq.pair ((pull_pr he (.const s) .snd).pair (transport_pr he .snd s hp))).to₂

variable {e : ℕ} {v : ℕ → Pt → ℝ} {F G : Pt → Pt}

theorem literal_eval (h : Chain.System e v) (c : ℕ) :
    ∀ᶠ z in 𝓝 (0:Pt), Chain.eval v (literal e c) z = read c := by
  have hi : ¬ c + (get e).1.length < (get e).1.length := not_lt.mpr (Nat.le_add_left _ _)
  filter_upwards [h.env_value (literal e c)] with z hz
  rw [← hz]
  simp [literal,value,word,env,hi,initial,row]

private theorem eval_mul (v : ℕ → Pt → ℝ) (z : Pt) (p q : Poly) :
    Chain.eval v (times p q) z = Chain.eval v p z * Chain.eval v q z :=
  times_value _ _ _

private theorem eval_add (v : ℕ → Pt → ℝ) (z : Pt) (p q : Poly) :
    Chain.eval v (p ++ q) z = Chain.eval v p z + Chain.eval v q z :=
  value_append _ _ _

theorem pair_transport (h : Chain.System e v) (p : Pair) (s : Bool) (k : ℕ) :
    ∀ᶠ z in 𝓝 (0:Pt), pair (transport e k s p) (pullGenerators v s k) z =
      adj s (read k) z (pair p v (chart s (read k) z)) := by
  have hm : read minusName = -1 := by
    simpa [minusName,Isolates.Level.read] using (algebraicNames.rat (-1)).choose_spec
  filter_upwards [(Resolve.chart_tendsto s (read k)).eventually
    ((literal_eval h k).and (literal_eval h minusName))] with z hz
  have hu (q : Poly) : Chain.eval (pullGenerators v s k) (upTwo q) z =
      Chain.eval v q (chart s (read k) z) := upTwo_value s k z q
  have hx : Chain.eval (pullGenerators v s k) [[0]] z = z 0 := by
    simp [Chain.eval,atPoint,value,word,pullGenerators]
  have hy : Chain.eval (pullGenerators v s k) [[1]] z = z 1 := by
    simp [Chain.eval,atPoint,value,word,pullGenerators]
  have hi : Chain.eval (pullGenerators v s k) [[]] z = 1 := by
    simp [Chain.eval,value,word]
  funext i
  cases s <;> fin_cases i <;>
    simp [pair,transport,adj,BlowupJet.sign,BlowupJet.first,BlowupJet.second,
      eval_mul,eval_add,hu,hx,hy,hi,hz.1,hz.2,hm] <;> ring

theorem pair_root (he : ∀ᶠ z in 𝓝 (0:Pt), ∀ k, F z k = value (fun i => v i z) (field e k)) :
    Resolve.Exceptional none (pair (field e 0,field e 1) v) F := by
  refine ⟨0,0,fun _ => 1,by simp,by simp,analyticAt_const,one_ne_zero,?_⟩
  filter_upwards [he] with z hz
  simp only [pow_zero,one_mul,one_smul]
  funext i
  fin_cases i
  · exact (hz 0).symm
  exact (hz 1).symm

private theorem adj_smul (s : Bool) (c : ℝ) (z y : Pt) (r : ℝ) :
    adj s c z (r • y) = r • adj s c z y := by
  funext i
  fin_cases i <;> simp [adj] <;> ring

theorem raw_down {p : Pair} {a : Option Bool} {s : Bool} {k m : ℕ} {A : Resolve.Jet}
    (h : Chain.System e v) (ha : Resolve.Exceptional a (pair p v) F)
    (hc : s = true → read k = 0) (hs : Step A F s (read k) m G) :
    Resolve.Exceptional (some (Resolve.incident a s (read k)))
      (pair (transport e k s p) (Chain.pullGenerators v s k)) G := by
  have ht : ∀ᶠ z in 𝓝 (0:Pt), F (chart s (read k) z) = z 0 ^ 0 • (F ∘ chart s (read k)) z :=
    Eventually.of_forall fun _ => by simp
  obtain ⟨r,t,U,_,ht',hu,hn,he⟩ := ha.step hc ht
  refine ⟨r+m,t,U,by simp,ht',hu,hn,?_⟩
  filter_upwards [he,hs.factor,pair_transport h p s k] with z hz hs' hp
  simp only [Function.comp_apply] at hz
  rw [hp,hz,adj_smul,hs',smul_smul,pow_add]
  congr 1
  ring

end Plane.Foliate.Route
