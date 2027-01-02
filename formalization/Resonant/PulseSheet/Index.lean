module
public import Resonant.PulseSheet.Folds

@[expose] public noncomputable section
namespace Corner.PulseSheet
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Corner.Germ Corner.Separation
variable {ι : Type} {R : Regime ι} {n k i j : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ c ε b y x Y P W : ℝ}
open Turning
variable {A : Base N} {ξ : ℝ → Line} {σ : ScalarChart N} {z : E N} {r a u : ℝ}

lemma potential (hs : ∀ t ∈ timeBox H p, Slice A A.d U χ H L T t) :
    ContinuousOn (fun t => Crossing.potential A U (timeH H t)) (timeBox H p) := by
  have he : ContinuousOn (potD A A.d U H) (timeBox H p) := by
    intro t ht
    have hs := hs _ ht
    exact ((((time_smooth H).continuous.continuousAt.pow 2).inv₀
      (pow_ne_zero _ hs.time.ne')).smul hs.potential.smooth.continuousAt).continuousWithinAt
  exact he.congr fun t ht => (hs _ ht).pot_eq.symm

lemma ordered_cont (hs : ∀ t ∈ timeBox H p, Slice A A.d U χ H L T t) (j : ℕ) :
    ContinuousOn (fun t => Crossing.level A U j (timeH H t)) (timeBox H p) := by
  have hr : ContinuousOn (fun t => Crossing.reduced A U j (timeH H t)) (timeBox H p) := by
    intro t ht
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp
      ((potential hs) t ht).tendsto _ hε] with u hu hi
    exact (level_dist (B := A) (hs u hu).regular (hs t ht).regular j).trans_lt hi
  exact (((time_smooth H).continuous.continuousOn.pow 2).mul hr).congr
    fun _ _ => Crossing.level_eq .. 

lemma margin (hs : ∀ t ∈ timeBox H p, Slice A A.d U χ H L T t)
    (ht : t ∈ timeBox H p) (h : |Crossing.level A U j (timeH H t)| ≤ H^L/2) :
    Margin A U (timeH H t) j (H^L) := by
  obtain ⟨k,hk,_⟩ := (hs t ht).margin
  have he : j = k := by
    by_contra hn
    have ha : 3*H^L/4 ≤ |Crossing.level A U j (timeH H t)| := hk.away j hn
    linarith only [ha,h,hk.pos]
  exact he.symm ▸ hk

theorem index (hs : ∀ t ∈ timeBox H p, Slice A A.d U χ H L T t) (hH : 0 < H) :
    ∃ j, Count A.d H (U H) (Iio (-(H^L/2))) j ∧
      ∀ t ∈ timeBox H p, Margin A U (timeH H t) j (H^L) := by
  have h₀ : (0:ℝ) ∈ timeBox H p := abs_le.mp (abs_zero.le.trans (Real.rpow_nonneg hH.le p))
  obtain ⟨j,hj,_⟩ := (hs _ h₀).margin
  have hm : Margin A U (timeH H 0) j (H^L) := hj
  refine ⟨j,by simpa only [time_zero] using hm.below,fun t ht => margin hs ht ?_⟩
  by_contra! h
  have he : |Crossing.level A U j (timeH H 0)| ≤ H^L/2 :=
    by linarith only [hm.center,hm.pos]
  obtain ⟨u,hu,heq⟩ := isPreconnected_Icc.intermediate_value h₀ ht
    (ordered_cont hs j).abs (show H^L/2 ∈ Icc _ _ from ⟨he,h.le⟩)
  change |Crossing.level A U j (timeH H u)| = H^L/2 at heq
  have hu' := margin hs hu heq.le
  linarith only [hu'.center,hu'.pos,heq]


end Corner.PulseSheet
