module
public import Resonant.MeanSpec.Distance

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
variable (H : Aligned R v B S D Λ a δ P Q F G L I α β Y W)
include H

lemma Aligned.sample_diff (hb : 0 < b) (hb' : b < B.d.r₀) :
    Cost R true (fun i => sample B (Y i - choice (band B.d D b) Y W i • W i)) := by
  have h₂ := H.right.reg.scale (sign_cost R (band B.d D b) Y W)
  refine (H.sup hb hb').congr ?_
  filter_upwards [H.left.reg.cont,h₂.cont,H.right.reg.cont] with i hi he hk
  rw [sample_sub B hi he,sample_scale B hk]
  rfl

lemma Aligned.inside (hb : 0 < b) (hb' : b < B.d.r₀) (n : ℕ) (K : ℝ) :
    ∀ᶠ i in R.l, SpatialBound B.d.Ω (Y i - choice (band B.d D b) Y W i • W i)
      n (R.h i^K) := by
  have h₂ := H.right.reg.scale (sign_cost R (band B.d D b) Y W)
  exact (H.left.reg.sub h₂).flat (H.sample_diff hb hb') n K

lemma Aligned.agree (hb : 0 < b) (hb' : b < B.d.r₀) (n : ℕ) (K : ℝ) :
    ∀ᶠ i in R.l, AgreeModes B.d B.d (band B.d D b) (Y i) (W i) n (R.h i^K) := by
  have ht := band_domain B.ok H.bridge.left.setup.label hb'
  filter_upwards [H.left.reg.int,H.right.reg.int,H.orientation hb hb',
    H.left.spatial_off hb hb' n K,H.right.spatial_off hb hb' n K,H.inside hb hb' n K]
    with i hi hj ho hl hr hh
  exact ⟨hi,hj,ho.1,hl,hr,fun x hx => hh _ (ht hx)⟩


end Corner.MeanSpec
