module
public import Resonant.Locality.Interior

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


lemma SliceCut.support (hf : SliceCut B.d D b c f) (hD : Label B.d D) : tsupport f ⊆ B.d.Ω :=
  hf.supp.trans (strip_domain B.ok hD hf.stop)

lemma SliceCut.abs (hf : SliceCut d D b c f) (x : E N) : |f x| ≤ 1 :=
  (abs_of_nonneg (hf.bounds x).1).trans_le (hf.bounds x).2

lemma SliceCut.excess (hf : SliceCut d D b c f) (x : E N) : |1-f x| ≤ 1 :=
  (abs_of_nonneg (sub_nonneg.mpr (hf.bounds x).2)).trans_le (sub_le_self _ (hf.bounds x).1)

namespace Wave
variable (M : Wave R v B D U F S a α Y)
include M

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
  obtain ⟨f,hf⟩ := cut B.ok M.site.label hc hc' (hb'.trans hr')
  have hi := (M.reg.mul (f := 1-f) (fun _ _ => contDiffAt_const.sub hf.reg.contDiffAt)).flat
    (M.loss hf) n K
  filter_upwards [hi] with i hi x hx
  have he : Y i =ᶠ[𝓝 x] (1-f)*Y i := by
    filter_upwards [hf.off (fun h => hx.2 (strip_sub hb' h))] with y hy
    simp [hy]
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hi x hx.1

end Wave

end Corner.Locality
