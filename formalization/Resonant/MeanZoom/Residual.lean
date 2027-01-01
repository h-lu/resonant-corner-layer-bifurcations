module
public import Resonant.MeanZoom.Chart

@[expose] public noncomputable section
namespace Corner.MeanZoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Field N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A P Q : ι → Field N}
  {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {W : Jets N} {Y : Directions N}

variable (J : Sheet v d S D R)
include J

lemma Sheet.res_smooth : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S, Smooth d.closed (errorR d D R p t) := by
  obtain ⟨_,_,_,_,_,hb⟩ := J.bounds
  obtain ⟨_,_,hC⟩ := hb.2.1 0 0 1 zero_lt_one
  filter_upwards [hC] with t ht p hp x hx
  have hh := (ht _ ⟨p,hp,rfl⟩ D J.label x hx).1 x hx
  simpa only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one] using! hh

lemma Sheet.res_bound (j : ℕ) (K : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ x ∈ d.closed,
      ‖iteratedFDeriv ℝ j (errorR d D R p t) x‖ ≤ t^K := by
  obtain ⟨_,_,_,_,_,hb⟩ := J.bounds
  obtain ⟨C,_,hC⟩ := hb.2.1 0 j (|K|+1) (by positivity)
  filter_upwards [hC,absorb C K] with t ht he p hp x hx
  have hh := (ht _ ⟨p,hp,rfl⟩ D J.label x hx).2.1
  exact le_trans (by simpa only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one] using! hh) he

lemma Sheet.res_value (K : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S, SupLE d (errorR d D R p t) (t^K) := by
  filter_upwards [J.res_bound 0 K] with t ht p hp x hx
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using ht p hp x hx

lemma Sheet.res_small (hP : ∀ᶠ i in l, P i ∈ S) (hh : Tendsto h l (𝓝[>] 0))
    (K : ℝ) (hc : ∀ᶠ i in l, |c i| ≤ (h i ^ K)⁻¹) :
    SmallJets l d c (resR d D R P h) := by
  refine ⟨?_,fun n ε he => ?_⟩
  · filter_upwards [hP,hh.eventually J.res_smooth] with i hp hs using hs _ hp
  filter_upwards [hc,hh.eventually (J.res_bound n (K+1)),hP,
    hh.eventually eventually_mem_nhdsWithin,(hh.mono_right nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds he)] with i hi hb hPi hp ht x hx
  have h0 : 0 < h i := hp
  refine le_trans (mul_le_mul hi (hb _ hPi x hx) (norm_nonneg _) (by positivity)) ?_
  rw [Real.rpow_add_one h0.ne',inv_mul_cancel_left₀ (by positivity)]
  exact le_of_lt ht


end Corner.MeanZoom
