module
public import Resonant.Separation.Amplitude

@[expose] public noncomputable section
namespace Corner.Separation
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ : ℝ}
open Directional Corner.Germ
variable {P W : ℝ}

def amplitudePath (B : Base N) (f : ι → RealPath N) (z : (ι × ℝ) × ℝ) :=
  waves B f z.1.1 0 (z.1.2,z.2)

lemma Source.wave_flat (s : Source B R L A₀ T p f) :
    Cost (narrow (during R p)) true (amplitudePath B f) := by
  let S := during R p
  obtain ⟨C,hC,hb⟩ := s.bounds 1
  obtain ⟨D,hD,hv⟩ := Variation.Growth.finish (s.vector 0).base.val S.scale
  have hC' : Cost S false (fun i => C * S.h i ^ (-C)) :=
    (Cost.power S (-C)).mul_left (Cost.const S C)
  have hD' : Cost S false (fun i => D * S.h i ^ (-D)) :=
    (Cost.power S (-D)).mul_left (Cost.const S D)
  have he := (narrow_var S).mul_left (narrowed (hC'.add hD'))
  intro A
  have hh := Isolate.small he A (show (0:ℝ) < 1/2 by norm_num)
  have hd : ∀ᶠ i in R.l, R.h i^(A+1) ≤ 1/2 * R.h i^A := by
    filter_upwards [R.pos,R.zero.eventually (Iic_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hi h
    rw [Real.rpow_add_one hi.ne',mul_comm]
    exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hi.le A)
  apply narrow_iff.mpr
  filter_upwards [narrow_iff.mp hh,eventually_ge_atTop T] with W hW hw
  apply boxes_iff.mpr
  apply over_iff.mpr
  filter_upwards [s.slices,s.small (A+1),R.scale,hb,over_iff.mp hv,hd,
    over_iff.mp (boxes_iff.mp hW)] with i hs ht hp h₁ h₂ h₃ h₄ t h x hx
  have hhx : |x| ≤ R.h i^T := hx.trans (Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2 hw)
  refine (amplitude (hs.self_of_nhds t h) h hhx (Real.rpow_nonneg hp.1.le _) (h₂ _ h) ht h₁).trans ?_
  have hg : ‖(C * R.h i^(-C) + D * R.h i^(-D))*x‖ < 1/2 * R.h i^A := h₄ _ h _ hx
  have hi := hp.1
  rw [norm_mul,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs] at hg
  change R.h i^(A+1) + (C * R.h i^(-C) + D * R.h i^(-D))*|x| ≤ R.h i^A
  linarith only [h₃,hg]
end Corner.Separation
