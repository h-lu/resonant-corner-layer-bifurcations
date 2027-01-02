module
public import Resonant.Locality.Exterior

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


open RankOne

structure Bridge (v : Normal) (B B' : Base N) (D : Set (E N)) (U V F G : Family N)
    (S : Set ℝ) (a : ℝ) : Prop where
  calibrated : Calibrated v
  link : Linked v B.d B'.d D U V
  left : Site v B D U F S a
  right : Site v B' D V G S a

lemma Bridge.symm (L : Bridge v B B' D U V F G S a) : Bridge v B' B D V U G F S a :=
  ⟨L.calibrated,L.link.symm,L.right,L.left⟩

lemma Bridge.slice (L : Bridge v B B' D U V F G S a) (hf : SliceCut B.d D b c f)
    (hc : c < B'.d.r₀) : SliceCut B'.d D b c f := by
  refine ⟨hf.start,hf.lt,hc,hf.reg,?_,?_,hf.bounds⟩
  · rw [strip,← L.link.tube]
    exact hf.on
  rw [strip,← L.link.tube]
  exact hf.supp

abbrev onSet (R : Regime ι) (T : Set (E N)) := across R (fun _ => T)
def eval (Y : ι → Field N) (p : ι × E N) := Y p.1 p.2

lemma on_mem (R : Regime ι) (T : Set (E N)) : ∀ᶠ p in (onSet R T).l, p.2 ∈ T :=
  over_iff.mpr (Eventually.of_forall fun _ _ h => h)

lemma on_fst (R : Regime ι) (T : Set (E N)) : Tendsto Prod.fst (onSet R T).l R.l :=
  range_fst R (fun _ => T)

lemma on_iff {P : ι × E N → Prop} :
    (∀ᶠ p in (onSet R T).l, P p) ↔ ∀ᶠ i in R.l, ∀ x ∈ T, P (i,x) := Iff.rfl

lemma flat_iff : FlatOnSet R (fun _ => T) Y ↔ Cost (onSet R T) true (eval Y) := by
  unfold FlatOnSet
  simp only [← Real.norm_eq_abs]
  exact Iff.rfl

lemma point_cost {b : Bool} (hs : T ⊆ B.d.closed)
    (he : ∀ᶠ i in R.l, Realizes B (Y i) (p i)) (h : Cost R b p) :
    Cost (onSet R T) b (eval Y) := by
  apply Cost.of_le (pull h (S := onSet R T) (on_fst R T) (fun _ => rfl))
  filter_upwards [on_mem R T,(on_fst R T).eventually he] with x hx hi
  rw [eval,hi ⟨x.2,hs hx⟩]
  exact ContinuousMap.norm_coe_le_norm ..

lemma fixed_bound {g : Field N} (hg : ∀ x, |g x| ≤ 1) (R : Regime ι) (T : Set (E N)) :
    Cost (onSet R T) false (fun x => g x.2) :=
  Cost.of_le (Rate.const _ zero_le_one) (Eventually.of_forall fun _ => hg _)

lemma compact_bound (B : Base N) (hT : T ⊆ B.d.closed) (Y : ι → Field N)
    (h : ∀ᶠ i in R.l, ContinuousOn (Y i) B.d.closed)
    (hc : Cost R false (fun i => sample B (Y i))) :
    Cost (onSet R T) false (eval Y) :=
  point_cost hT (h.mono fun _ hi => read_sample B hi) hc

end Corner.Locality
