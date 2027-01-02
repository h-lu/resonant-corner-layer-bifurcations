module
public import Resonant.Common.Series

@[expose] public noncomputable section
namespace Corner.Common
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Crossing Away Isolate RankOne
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N} {D : Set (E N)} {U V : Family N}
  {v : Normal} {p u w : Field N} {i j k n M : ℕ} {a b c h r s t L A C θ K T β ε : ℝ}
  {ι κ : Type} {R : Regime ι} {H : ℕ → ℝ} {I : ℕ → ℕ} {σ : ι → ℝ} {flat : Bool}


namespace Series
variable (F : Series B v D H L A)

def Fast (c : ℝ) :=
  0 < c ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ a, |a| ≤ c → ∀ φ,
    Mode F.base.d h (F.U h) a φ → c ≤ speedForm F.base.d F.U h φ

lemma fast (hv : Calibrated v) (hD : Label B.d D) : ∃ c, F.Fast c :=
  Concentration.positive F.base.ok hv hD F.ref

lemma start_zero : SeqFlat H (fun i => value F.base F.U (H i) (F.J i) 0) := by
  simp only [value_zero]
  exact F.start

lemma bands (hh : Down H) (hL : 0 < L) (hc : F.Fast c) (hq : 1 < s) (hs : s < r)
    (hf : ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ H i ^ s →
      Frame F.base F.U (timeH (H i) t) (F.J i) (H i^L) (H i^A)) :
    ∀ᶠ i in atTop, ∃ ψ, SpectralBand F.base F.U (H i) (F.J i) L A r c ψ := by
  obtain ⟨ε,he,hg⟩ := interval F.base F.ref.1
  have hε : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 ε := Ioo_mem_nhdsGT he
  filter_upwards [hf,down_one hh (hε.and hc.2),F.init,shorter hh hs,shorter hh hq,
      (rpow_down hh hL).eventually (gt_mem_nhds hc.1)] with i hi ht hj hr hq h₃
  obtain ⟨_,hj⟩ := hj
  rw [Real.rpow_one] at hq
  obtain ⟨ψ,hψ⟩ := Isolate.band (i := F.J i) (a := H i ^ L) (b := H i ^ A) hg (hh.1 i) hr
    (fun t h => ⟨hi t h,(ht t (h.trans hq.le)).1⟩)
  refine ⟨ψ,hψ,fun t h => ?_,hψ.initial (Real.rpow_nonneg (hh.1 i).le _) hj⟩
  have hh' := ht t ((h.trans hr.le).trans hq.le)
  have heq := hψ.speed h hg hh'.1
  refine ⟨heq.symm ▸ hh'.2 _ ?_ (ψ t) (hψ.mode t h),heq⟩
  have hm : |value F.base F.U (H i) (F.J i) t| < H i ^ L / 8 :=
    (hψ.frame t h).margin.center
  change H i ^ L < c at h₃
  linarith only [hm,h₃,hc.1]

end Series

theorem common_bands (B : Base N) (hv : Calibrated v) (hD : Label B.d D)
    (hh : Down H) (hL : 0 < L) (A : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∀ F : Series B v D H L A, ∀ c, F.Fast c →
      ∀ᶠ i in atTop, ∃ ψ, SpectralBand F.base F.U (H i) (F.J i) L A s c ψ := by
  obtain ⟨q,h₁,h₂⟩ := ((common_frame B hv hD hh L A).and (eventually_gt_atTop 1)).exists
  filter_upwards [eventually_gt_atTop q] with s hs F c hc
  exact F.bands hh hL hc h₂ hs (h₁ F)

end Corner.Common
