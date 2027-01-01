module
public import Resonant.Recurrence.Screen

@[expose] public noncomputable section
namespace Corner.Recurrence
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B : Base N} {x y : E N} {D : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b c k h r s t R C ε L A : ℝ} {u v w z : X B} {H : ℕ → ℝ}
  {v₀ : Normal} {U V : Family N} {σ : Bool}
  {ι : Type} {l : Filter ι}


def Live (d : Data N) (U : Family N) (R s : ℝ) :=
  0 < R ∧ ∀ t : ℝ, |t| ≤ R^s → ∀ x ∈ d.closed,
    ContinuousAt (fun h => U h x) (timeH R t)

lemma live (hu : SmoothN d U) (hh : Down H) (hs : 1 < s) :
    ∀ᶠ i in atTop, Live d U (H i) s := by
  filter_upwards [Common.Series.down_one hh hu,Isolate.shorter hh hs] with i hi hs
  rw [Real.rpow_one] at hs
  refine ⟨hh.1 i,fun t ht x hx => ?_⟩
  exact ((hi t (ht.trans hs.le)).2 x hx).continuousAt.comp
    (f := fun h => (h,x)) (continuousAt_id.prodMk continuousAt_const)

lemma fail_limit {P Q : ℕ → X B} {T : ℕ → ℝ} (ht : Tendsto T atTop (𝓝 h))
    (hu : Tendsto Q atTop (𝓝 u)) (hz : Tendsto P atTop (𝓝 z))
    (he : ∀ i, ¬ (linear (T i) (Q i) (P i)).IsInvertible) :
    ¬ (linear h u z).IsInvertible := by
  intro hi
  have hl := linear_cont ht hu hz
  obtain ⟨i,h⟩ := (hl.eventually
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem hi)).exists
  exact he i h

theorem bad_closed (hl : Live B.d U R s) (D : Set (E N)) (M : ℕ) (σ : Bool) :
    IsClosed (bad B D U M R s σ) := by
  apply IsSeqClosed.isClosed
  intro P z hp hz
  choose T hT hT' Q hQ he hn using hp
  obtain ⟨t,ht,τ,hτ,ht'⟩ := isCompact_Icc.tendsto_subseq
    (x := T) (fun i => abs_le.mp (hT i))
  have hh : 0 < timeH R t := mul_pos hl.1 (Real.exp_pos _)
  have hA : Tendsto (fun i => timeH R (T (τ i))) atTop (𝓝 (timeH R t)) :=
    ht'.rexp.const_mul R
  have hp' := hz.comp hτ.tendsto_atTop
  obtain ⟨b,hb⟩ := hz.norm.bddAbove_range
  have hbound (i) : ‖Q i‖ ≤ 2*‖gap B‖+1+b := by
    have he := norm_add_le_of_le (hQ i).bound (show ‖P i‖ ≤ b from hb (mem_range_self i))
    rwa [sub_add_cancel] at he
  obtain ⟨ρ,hρ,u,hu,hu'⟩ := Transversality.extract (pow_pos hh 3) (hA.pow 3)
    (fun _ => pow_pos (mul_pos hl.1 (Real.exp_pos _)) 3) hp'
    (W := Q ∘ τ) (fun i => hbound _) (fun i => he _)
  have ht'' := hA.comp hρ.tendsto_atTop
  have hz' := hp'.comp hρ.tendsto_atTop
  refine ⟨t,abs_le.mpr ht,?_,u,Screen.limit ht'' hu' hz' (hl.2 t (abs_le.mpr ht))
    (fun _ => hQ _),hu,fun h => fail_limit ht'' hu' hz' (fun i => hn _ h)⟩
  intro h
  exact tendsto_nhds_unique ht' (tendsto_const_nhds.congr fun i => (hT' (τ i) h).symm)

end Corner.Recurrence
