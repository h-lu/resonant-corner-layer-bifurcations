module
public import Resonant.Locality.Gain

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


lemma sample_scale (B : Base N) (hu : ContinuousOn u B.d.closed) (s : ℝ) :
    sample B (s • u) = s • sample B u :=
  sample_of (continuousOn_const.smul hu) ((read_sample B hu).smul _)

lemma RegularSet.scale (h : RegularSet B R Y) (ha : Cost R false α) :
    RegularSet B R (fun i => α i • Y i) := by
  constructor
  · filter_upwards [h.1] with i hi
    obtain ⟨f,hf,he⟩ := hi
    exact ⟨α i • f,fun _ hx => contDiffAt_const.smul (hf _ hx),
      fun _ hx => by simp only [Pi.smul_apply,he hx]⟩
  intro n
  exact ((h.2 n).smul ha).congr (h.cont.mono fun _ hi => sample_scale B hi _)

lemma RegularSet.sub (h : RegularSet B R Y) (g : RegularSet B R W) :
    RegularSet B R (fun i => Y i - W i) := by
  constructor
  · filter_upwards [h.1,g.1] with i hi hj
    obtain ⟨f,hf,he⟩ := hi
    obtain ⟨u,hu,he'⟩ := hj
    exact ⟨f-u,fun _ hx => (hf _ hx).sub (hu _ hx),fun _ hx => by simp [he hx,he' hx]⟩
  intro n
  exact ((h.2 n).sub (g.2 n)).congr ((h.cont.and g.cont).mono fun _ hi => sample_sub B hi.1 hi.2)

variable {L : ℝ} {I : ι → ℕ}
namespace Aligned
variable (H : Aligned R v B B' D U V F G S a L I α β Y W)
include H

lemma inside (hf : SliceCut B.d D b c f) (hf' : SliceCut B'.d D b c f) (n : ℕ) (K : ℝ) :
    ∀ᶠ i in R.l, SpatialBound (band B'.d D b) (Y i - choice (band B'.d D b) Y W i • W i)
      n (R.h i^K) := by
  let T := band B'.d D b
  have h₁ := H.left.transfer hf (hf'.support H.bridge.right.label)
  have h₂ := H.right.reg.scale (sign_cost R T Y W)
  have hh := h₁.sub h₂
  have hc : Cost R true (fun i => sample B' (f*Y i - choice T Y W i • W i)) := by
    refine (H.sup hf hf').congr ?_
    filter_upwards [h₁.cont,h₂.cont,H.right.reg.cont] with i hi he hk
    rw [sample_sub B' hi he,sample_scale B' hk]
    rfl
  filter_upwards [hh.flat hc n K] with i hi x hx
  have hu : Y i =ᶠ[𝓝 x] f*Y i := by
    filter_upwards [hf'.one B'.ok H.bridge.right.label hx] with y hy
    simp [hy]
  have he := hu.sub (EventuallyEq.refl (𝓝 x) (choice T Y W i • W i))
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hi _ (strip_domain B'.ok H.bridge.right.label (hf'.lt.trans hf'.stop) (band_sub le_rfl hx))

lemma agree (hf : SliceCut B.d D b c f) (hf' : SliceCut B'.d D b c f) (n : ℕ) (K : ℝ) :
    ∀ᶠ i in R.l, AgreeModes B.d B'.d (band B.d D b) (Y i) (W i) n (R.h i^K) := by
  have he : band B.d D b = band B'.d D b := H.bridge.link.tube _
  filter_upwards [H.left.reg.int,H.right.reg.int,H.orientation hf hf',
    H.left.spatial_off hf.start (hf.lt.trans hf.stop) n K,
    H.right.spatial_off hf'.start (hf'.lt.trans hf'.stop) n K,H.inside hf hf' n K]
    with i hi hj ho hl hr hh
  rw [he] at hl ⊢
  exact ⟨hi,hj,ho.1,hl,hr,hh⟩

end Aligned

end Corner.Locality
