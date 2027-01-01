module
public import Resonant.MeanSpec.Wave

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
namespace Wave
variable (M : Wave R v B S D Λ a δ P F α Y)
include M

lemma tail : FlatOnSet R (fun i => B.d.closed \ coreTube B.d D (R.h i)) Y := by
  intro K
  obtain ⟨n,hn⟩ := times_power M.cost K
  obtain ⟨c,hc,h⟩ := M.site.confined
  filter_upwards [hn,h,M.event,M.site.regular,
    R.down.eventually (exterior B.ok M.site.setup.label M.site.setup.pos hc n)]
    with i hi he hm h₁ h₂ x hx
  exact (h₂ (adjustedField B P F i) h₁.1 he _ hm.1 _ hm.2 _ (norm_nonneg _)
    (sup_sample B (classical_cont hm.2.1)) x hx.1 hx.2).trans hi

lemma off (hr : 0 < r) : FlatOnSet R (fun _ => B.d.closed \ band B.d D r) Y := by
  intro K
  have hh : Tendsto (fun i => Real.sqrt (R.h i)) R.l (𝓝 0) := by simpa using R.zero.sqrt
  filter_upwards [M.tail K,hh.eventually (Iio_mem_nhds hr)] with i hi he x hx
  exact hi x ⟨hx.1,fun h => hx.2 (strip_sub he h)⟩

lemma reg : RegularSet B R Y := ⟨M.smooth,M.jets⟩

lemma loss (hf : SliceCut B.d D b c f) :
    Cost R true (fun i => sample B ((1-f)*Y i)) := by
  refine cost_of_flat (Y := fun i => (1-f)*Y i)
    ((M.reg.mul (f := 1-f) (fun _ _ => contDiffAt_const.sub hf.reg.contDiffAt)).cont.mono
      fun _ hi => read_sample B hi) ?_
  intro K
  filter_upwards [M.off hf.start K,R.pos] with i hi hp x hx
  rw [Pi.mul_apply,Pi.sub_apply,Pi.one_apply,abs_mul]
  by_cases he : x ∈ band B.d D b
  · rw [hf.on x (band_sub le_rfl he),sub_self,abs_zero,zero_mul]; positivity
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.excess x)).trans (hi x ⟨hx,he⟩)

lemma spatial_off (hr : 0 < r) (hr' : r < B.d.r₀) (n : ℕ) (K : ℝ) :
    ∀ᶠ i in R.l, SpatialBound (B.d.Ω \ band B.d D r) (Y i) n (R.h i ^ K) := by
  obtain ⟨b,hb,hb'⟩ := exists_between hr
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  obtain ⟨f,hf⟩ := cut B.ok M.site.setup.label hc hc' (hb'.trans hr')
  have hi := (M.reg.mul (f := 1-f) (fun _ _ => contDiffAt_const.sub hf.reg.contDiffAt)).flat
    (M.loss hf) n K
  filter_upwards [hi] with i hi x hx
  have he : Y i =ᶠ[𝓝 x] (1-f)*Y i := by
    filter_upwards [hf.off (fun h => hx.2 (strip_sub hb' h))] with y hy
    simp [hy]
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hi x hx.1

end Wave



end Corner.MeanSpec
