module
public import Resonant.GrowthJets.Gain

@[expose] public noncomputable section
namespace Corner.GrowthJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
open Physical Outside Nonlinear Folds Reduce Away Locality RankOne Mobile
variable {N : ℕ} {d e : Data N} {x y z : E N} {u w f g φ ψ : Field N}
  {U V : Refs N} {S : Set (Data N)} {v : Normal} {δ : Line}
  {i j k n : ℕ} {a b c h r s t L K C ε : ℝ}
  {ι : Type} {R : Regime ι} {B B' : ι → Base N} {D T T' : ι → Set (E N)}
  {F G : ι → Family N} {Y W : ι → Field N} {α β : ι → ℝ} {I : ι → ℕ}
open Travel
variable {b₀ : Bool} {A : ι → Field N}

def representative (d : Data N) (f : Field N) :=
  if h : ∃ g, Smooth d.closed g ∧ Same d f g then h.choose else 0

abbrev regularize (B : ι → Base N) (Y : ι → Field N) :=
  fun i => representative (B i).d (Y i)

lemma rep (h : ∃ g, Smooth d.closed g ∧ Same d f g) :
    Smooth d.closed (representative d f) ∧ Same d f (representative d f) := by
  rw [representative,dite_eq_left h]
  exact h.choose_spec

abbrev solution (R : Regime ι) (F : ι → Family N) := fun i => F i (R.h i)

abbrev mean (B : ι → Base N) := fun i => (B i).d.p
abbrev gap (B : ι → Base N) := fun i => (B i).d.q

abbrev remainder (R : Regime ι) (U : Refs N) (B : ι → Base N)
    (D : ι → Set (E N)) (F : ι → Family N) := fun i =>
  if solution R F i = reference U B D i (R.h i) then
    residual (B i).d (reference U B D i) (R.h i) else 0

lemma fixed_data (hs : SmoothCompactData S) (hb : ∀ᶠ i in R.l, (B i).d ∈ S) (k : ℕ) :
    Tower R false B (mean B) k ∧ Tower R false B (gap B) k := by
  constructor
  · refine ⟨Eventually.of_forall fun i => (B i).ok.mean_smooth,fun j _ => ?_⟩
    obtain ⟨C,hC,he⟩ := means hs j
    exact Cost.of_le (Rate.const _ hC.le) (over_iff.mpr (hb.mono fun _ hi => he _ hi))
  refine ⟨Eventually.of_forall fun i => (B i).ok.gap_smooth,fun j _ => ?_⟩
  obtain ⟨C,hC,he⟩ := gaps hs j
  exact Cost.of_le (Rate.const _ hC.le) (over_iff.mpr (hb.mono fun _ hi => he _ hi))

variable (H : Trial R v S U a δ B D F)
include H

lemma residual_rate (j : ℕ) :
    ∃ C > 0, ∀ᶠ i in R.l, Smooth (B i).d.closed (remainder R U B D F i) ∧
      SpatialBound (B i).d.closed (remainder R U B D F i) j C := by
  obtain ⟨_,_,_,h⟩ := H.setup.refs.some.bounds
  obtain ⟨C,hC,hb⟩ := h.2.1 0 j 1 one_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [H.mem,H.label,R.down.eventually hb,R.scale] with i hm hl hi hp
  unfold remainder
  split
  · have hh (x) (hx : x ∈ (B i).d.closed) := hi _ hm _ hl x hx
    simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one,Real.rpow_one] at hh
    refine ⟨fun x hx => (hh x hx).1 _ hx,fun x hx =>
      (hh x hx).2.1.trans (mul_le_of_le_one_right hC.le hp.2)⟩
  refine ⟨fun _ _ => contDiffAt_const,fun x _ => ?_⟩
  by_cases hj : j = 0
  · subst j
    simpa [norm_iteratedFDeriv_zero] using hC.le
  simpa [show (0:Field N) = fun _ => 0 from rfl,iteratedFDeriv_const_of_ne hj] using hC.le

lemma residual_bound (k : ℕ) : Tower R false B (remainder R U B D F) k := by
  obtain ⟨_,_,hh⟩ := residual_rate H 0
  refine ⟨hh.mono fun _ hi => hi.1,fun j _ => ?_⟩
  obtain ⟨C,hC,h⟩ := residual_rate H j
  exact Cost.of_le (Rate.const _ hC.le) (over_iff.mpr (h.mono fun _ hi => hi.2))

end Corner.GrowthJets
