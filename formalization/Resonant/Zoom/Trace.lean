module
public import Resonant.Zoom.Covariance
public import Resonant.Zoom.State

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}



def restrict (d : Data N) (f : Field N) (s : ℝ) := fun y => f (d.atR y s)

lemma at_reg (hd : Geometry d) (hy : y ∈ d.surface) (s : ℝ) :
    ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ (fun x => d.atR x s) z :=
  (around_normal hd hy).mono fun _ hn => contDiffAt_id.add (hn.const_smul s)

lemma in_tube (hd : Geometry d) (hy : y ∈ d.surface) (hs : |s| < d.r₀) :
    d.atR y s ∈ d.Ω :=
  (Classical.choice (collar hd)).interior hd hy hs

lemma reg_restrict (hd : Geometry d) (hy : y ∈ d.surface) (hs : |s| < d.r₀)
    (hf : Smooth d.Ω f) : Around y (restrict d f s) := by
  have ht := at_reg hd hy s
  filter_upwards [ht,ht.self_of_nhds.continuousAt.eventually
    (hd.isOpen.eventually_mem (in_tube hd hy hs))] with z hz he
  exact (hf _ he).comp z hz

lemma local_trace (hd : Geometry d) (hy : y ∈ d.surface) (hs : |s| < d.r₀) :
    ∃ m : ℝ, |m| ≤ 1 ∧
      ∀ u, traceError d u s =ᶠ[𝓝 y] restrict d (u-d.p) s - (fun z => m*restrict d d.q s z) := by
  by_cases hz : s = 0
  · subst s
    exact ⟨0,by norm_num,fun _ => Eventually.of_forall fun _ => by simp [traceError,restrict]⟩
  have ht := reg_restrict hd hy hs (f := d.q) (fun _ hx => hd.gap_smooth _ (subset_closure hx))
  have hc : ContinuousAt (restrict d d.q s) y := (Eventually.self_of_nhds ht).continuousAt
  have hn : restrict d d.q s y ≠ 0 := (Classical.choice (collar hd)).away hd hy hs hz
  rcases hn.lt_or_gt with h|h
  · refine ⟨-1,by norm_num,fun u => ?_⟩
    filter_upwards [hc.eventually (Iio_mem_nhds h)] with z hz'
    simp only [traceError,restrict,ite_eq_right (by exact hz),Pi.sub_apply,neg_one_mul,
      abs_of_neg (show d.q (d.atR z s) < 0 from hz')]
  · refine ⟨1,by norm_num,fun u => ?_⟩
    filter_upwards [hc.eventually (Ioi_mem_nhds h)] with z hz'
    simp only [traceError,restrict,ite_eq_right (by exact hz),Pi.sub_apply,one_mul,
      abs_of_pos (show 0 < d.q (d.atR z s) from hz')]

lemma trace_around (hd : Geometry d) (hy : y ∈ d.surface) (hs : |s| < d.r₀)
    (hf : Smooth d.Ω f) : Around y (traceError d f s) := by
  obtain ⟨m,_,h⟩ := local_trace hd hy hs
  have hu := reg_restrict hd hy hs (f := f-d.p)
    (fun _ hx => (hf _ hx).sub (hd.mean_smooth _ (subset_closure hx)))
  have hq := reg_restrict hd hy hs (f := d.q) (fun _ hx => hd.gap_smooth _ (subset_closure hx))
  filter_upwards [hu,hq,(h f).eventuallyEq_nhds] with z hz he ht
  exact (hz.sub (contDiffAt_const.mul he)).congr_of_eventuallyEq ht

lemma trace_cov (hd : Geometry d) (hy : y ∈ d.surface) (hs : |s| < d.r₀)
    (hf : Smooth d.Ω f) (n) (v : Fin n → E N) :
    |cov d (restrict d (f-d.p) s) n y v| ≤ |cov d (traceError d f s) n y v| +
      |cov d (restrict d d.q s) n y v| := by
  obtain ⟨m,hm,h⟩ := local_trace hd hy hs
  have hu := reg_restrict hd hy hs (f := f-d.p)
    (fun _ hx => (hf _ hx).sub (hd.mean_smooth _ (subset_closure hx)))
  have hq := reg_restrict hd hy hs (f := d.q) (fun _ hx => hd.gap_smooth _ (subset_closure hx))
  have hk : Around y (fun z => m*restrict d d.q s z) :=
    (show ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ (restrict d d.q s) z from hq).mono
      fun _ hz => contDiffAt_const.mul hz
  rw [cov_congr d (h f),cov_minus (around_normal hd hy) hu hk,ten_linear]
  have hb := abs_sub_abs_le_abs_sub (cov d (restrict d (f-d.p) s) n y v)
    (m*cov d (restrict d d.q s) n y v)
  rw [abs_mul] at hb
  linarith [mul_le_of_le_one_left (abs_nonneg (cov d (restrict d d.q s) n y v)) hm]

end Corner.Zoom

