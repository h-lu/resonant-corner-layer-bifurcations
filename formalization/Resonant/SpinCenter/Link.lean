module
public import Resonant.SpinCenter.Rates

@[expose] public noncomputable section
namespace Corner.SpinCenter
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open Away (Regime)
open CubicDecay
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ : ℝ} {n m j : ℕ} {σ : Bool}
  {ι : Type} {R : Regime ι} {N : ι → ℕ}
open BandRank (box)
open BlockDegree (Narrow Ready Enough)
open CenterRank (single)
variable {J : ι → ℕ}
open SpinZero (Hit)
open Centers (energy energy_eq)
open Away (Cost Rate)
variable {s x y r B A : ℝ} {f : Line} {W V : ι → ℝ}

def Close (R : Regime ι) (v : Normal) (M : Cylinder) (ψ : Traveling)
    (N J : ι → ℕ) (W : ι → ℝ) :=
  ∀ K : ℝ, ∀ᶠ i in R.l, ∀ α β : ℂ, ‖α‖ ≤ 1 → ‖β‖ ≤ 1 → ∀ Q Q',
    Values v M ψ (R.h i) (N i) (J i) α β Q →
    Values v M ψ (W i) (N i) (J i) α β Q' → |Q-Q'| ≤ R.h i ^ K

lemma Anchor.ready (H : Hit R L N J) (G : Anchor R L N J W)
    (hv : Calibrated v) (hm : ModelSmooth M) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) (hs : SeparateDegrees v M) (hi : Interaction v M L ψ)
    (hc : Close R v M ψ N J W) (hT : 10 ≤ T) (K : ℝ) :
    ∀ᶠ i in R.l, Ready v M (R.h i) (box (R.h i) T) (R.h i ^ K) := by
  filter_upwards [H.high,H.selected hv hm ht hw hs hT,G.main hi K,hc (K+1),R.pos,
    R.zero.eventually (ge_mem_nhds (half_pos one_pos))] with i hh he hg hf hp hl
  obtain ⟨B,C,hB,hC,hq⟩ := hg
  refine SpinDegree.ready he hh.1 hB hC (by positivity) ?_
  intro α β hα hβ Q hQ
  obtain ⟨Q',hQ',he'⟩ := hq α β hα hβ
  have hm' := hf α β hα hβ Q Q' hQ hQ'
  rw [Real.rpow_add_one hp.ne'] at hm'
  linarith only [hm',he',abs_sub_le Q Q' (quartic B C α β),
    mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hp.le K)]

lemma high (hv : Calibrated v) (hm : ModelSmooth M) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) (hs : SeparateDegrees v M) (hi : Interaction v M L ψ)
    (hc : ∀ {ι : Type} (R : Regime ι) [R.l.NeBot] (N J : ι → ℕ) (W : ι → ℝ),
      Hit R L N J → Anchor R L N J W → Close R v M ψ N J W) : SpinZero.HighReady v M L := by
  intro ι R _ N J H T hT K
  obtain ⟨W,G⟩ := anchor hv ht hw H
  exact G.ready H hv hm ht hw hs hi (hc R N J W H G) hT K

end Corner.SpinCenter
