module
public import Resonant.Inner.Small

@[expose] public noncomputable section
namespace Corner.Inner
open Set Filter Topology Metric
open scoped Classical NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 500000
open MeasureTheory TopologicalSpace Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Separation
open scoped RealInnerProductSpace
variable {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V : Family N}
  {φ g : Field N} {w v : X B} {χ : RealChart N} {H L A T p K P W M a b c r t s h x y : ℝ}
  {ι : Type} {R : Regime ι} {f : ι → RealPath N}

def AllSmall (d : Data N) (U : Family N) (χ : RealChart N) (H t b : ℝ) :=
  ∀ y, y^2 = -χ.m t →
    SupLE d (χ.u t y - U (timeH H t)) (timeH H t * b)

lemma small_root (q : Slice B d U χ H L T t)
    (hw : ∀ x, |x| ≤ H^T → ‖waveD B χ t x‖ ≤ b) :
    AllSmall d U χ H t b := by
  intro y hy
  obtain ⟨x,⟨hx,_,he⟩,_⟩ := q.minimum.2.2.2 y hy
  have hs := (q.graph hx).2.2.2.2.2.2.2.2.2.2
  rw [he] at hs
  intro z hz
  let z' : ↥B.d.closed := ⟨z,q.closed ▸ hz⟩
  have h₀ := ((waveD B χ t x).norm_coe_le_norm z').trans (hw x hx)
  rw [Pi.sub_apply,hs hz,lift,Pi.add_apply,add_sub_cancel_left,Pi.smul_apply,
    smul_eq_mul,abs_mul,abs_of_pos q.time]
  exact mul_le_mul_of_nonneg_left ((q.wave_real hx z') ▸ h₀) q.time.le

lemma tiny_waves (s₀ : Source B R L A T p f) (b : ℝ) :
    ∀ᶠ W : ℝ in atTop, ∀ᶠ i in R.l, ∀ t ∈ times R p i,
      ∀ x, |x| ≤ R.h i^W → ‖waveD B ((f i).graph 0) t x‖ ≤ R.h i^b :=
  (narrow_iff.mp (s₀.wave_flat b)).mono fun _ hw => over_iff.mp (boxes_iff.mp hw)

theorem all_small (s₀ : Source B R L A T p f) (b : ℝ) :
    ∀ᶠ P in atTop, ∀ᶠ i in R.l, ∀ t ∈ times R P i,
      AllSmall ((f i).data 0) ((f i).ref 0) ((f i).graph 0) (R.h i) t (R.h i^b) := by
  obtain ⟨K,hK⟩ := s₀.controls_at.exists
  obtain ⟨W,hW,hh,hw⟩ := ((s₀.recognized hK).and
    ((eventually_ge_atTop T).and (tiny_waves s₀ b))).exists
  filter_upwards [hW,eventually_ge_atTop p] with P hr hp
  have hs := Separation.inner (shorten s₀.toPaths hp) hh hr
  filter_upwards [hs.slices,hw,R.scale] with i hi ht h t h'
  exact small_root (hi.self_of_nhds t h') (ht _ (Icc_subset_Icc
    (neg_le_neg (Real.rpow_le_rpow_of_exponent_ge h.1 h.2 hp))
    (Real.rpow_le_rpow_of_exponent_ge h.1 h.2 hp) h'))

end Corner.Inner
