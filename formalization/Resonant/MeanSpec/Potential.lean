module
public import Resonant.MeanSpec.Trial

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}
variable (H : Trial R v B S D Λ a δ P F)
include H

lemma Trial.confined : ∃ c > 0, ∀ᶠ i in R.l, ∀ x ∈ B.d.closed,
    potF R B P F i x ≤ 2*a → x ∈ Locality.strip B.d D (c*R.h i) := by
  obtain ⟨c,hc,h⟩ := H.setup.low
  refine ⟨c,hc,?_⟩
  filter_upwards [H.zclose 1,H.picks,R.down.eventually h,R.zero.eventually
    (Iic_mem_nhds H.setup.pos)] with i hi hp he ht x hx hz
  have h' := hi _ hx
  rw [Pi.sub_apply,Real.rpow_one,refZ] at h'
  exact he _ hp _ hx (by linarith [(abs_le.mp h').1,show R.h i ≤ a from ht,H.setup.pos])

lemma Trial.lower : ∃ c > 0, ∃ C > 0, ∀ᶠ i in R.l,
    Counting.Lower B.d (adjustedField B P F i) c C (R.h i) ∧
      ∀ x ∈ B.d.closed, |potF R B P F i x| ≤ C * weight B.d (R.h i) x := by
  obtain ⟨c,hc,C,hC,hb⟩ := H.setup.weights
  refine ⟨c,hc,C+1,by positivity,?_⟩
  filter_upwards [H.regular,H.zclose 0,H.picks,R.down.eventually hb,R.pos] with i hr he hp hb hh
  have hz (x) (hx : x ∈ B.d.closed) :
      c * weight B.d (R.h i) x - (C+1) ≤ potF R B P F i x ∧
      |potF R B P F i x| ≤ (C+1)*weight B.d (R.h i) x := by
    have hu := he x hx
    rw [Pi.sub_apply,Real.rpow_zero,refZ] at hu
    have hw := hb _ hp x hx
    constructor
    · linarith [hw.1,(abs_le.mp hu).1]
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hu,abs_le.mp hw.2,Zoom.weight_ge B.d x hh]
  refine ⟨⟨B.ok,hh,hc,by positivity,?_,fun _ hx => (hz _ hx).1⟩,fun _ hx => (hz _ hx).2⟩
  exact (continuousOn_const.mul ((classical_cont hr.1).sub
    (fun x hx => (B.ok.mean_smooth _ hx).continuousAt.continuousWithinAt))).div_const _

lemma Trial.floor : ∃ C > 0, ∀ᶠ i in R.l, ∀ b, Level B.d (R.h i) (field B P F i) b → -C ≤ b := by
  obtain ⟨c,hc,C,hC,he⟩ := H.lower
  refine ⟨C,hC,?_⟩
  filter_upwards [he,H.regular,R.pos] with i hi hr hp b hb
  obtain ⟨u,hu⟩ := hb
  apply mode_floor (F := adjustedField B P F i) B.ok hp hr.1 hu
  intro x hx
  have h₀ := mul_nonneg hc.le (zero_le_one.trans (Zoom.weight_ge B.d x hp))
  linarith only [h₀,hi.1.low _ hx]

end Corner.MeanSpec
