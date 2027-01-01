module
public import Resonant.Mixed.Windows

@[expose] public noncomputable section
namespace Corner.Mixed
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away
variable {ι Y Z W V : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Regime ι} {τ : ι → Y} {n m k : ℕ} {b : Bool}
    {f g : ι → Y → Z} {P : (ι → Z) → Prop} {Q : (ι → W) → Prop}


open ScalarModel
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A]
    {d M a : ι → Y → ℝ} {v e : ι → Y → A} {l : ι → Y → A →L[ℝ] ℝ}
    {T : ι → Y → A →L[ℝ] A}

structure Inputs (R : Regime ι) (τ : ι → Y) (n : ℕ) (d M a : ι → Y → ℝ)
    (T : ι → Y → A →L[ℝ] A) (v e : ι → Y → A) (l : ι → Y → A →L[ℝ] ℝ) : Prop where
  dist : Path R τ false n d
  invDist : Path R τ false n (fun i x => (d i x)⁻¹)
  mass : Path R τ false n M
  invMass : Path R τ false n (fun i x => (M i x)⁻¹)
  eigen : Path R τ false n a
  right : Path R τ false n T
  vec : Path R τ false n v
  err : Path R τ true n e
  test : Path R τ false n l

namespace Inputs
variable (h : Inputs R τ n d M a T v e l)
include h

lemma core : Path R τ false n (fun i x =>
    base (d i x) (M i x) (T i x) (v i x) (l i x)) := by
  simp only [base,div_eq_mul_inv]
  have hv := h.vec.smul h.dist
  have ht := h.right.smul h.dist
  have hl := h.test.smul (h.dist.mul h.invMass)
  exact (h.dist.prod (h.dist.mul h.mass)).prod ((ht.prod hv).prod hl)

lemma noise : Path R τ true n (fun i x =>
    forcing (d i x) (M i x) (T i x) (e i x) (l i x)) := by
  simp only [forcing,div_eq_mul_inv,mul_inv_rev,← inv_pow]
  exact ((h.right.app h.err).smul (h.invDist.pow 7).neg).prod
    ((h.test.app h.err).mul ((h.invDist.pow 10).mul h.invMass))

lemma span : Path R τ false n (fun i x => M i x * (d i x)^5) :=
  h.mass.mul (h.dist.pow 5)

lemma inverse_span : Path R τ false n (fun i x => (M i x * (d i x)^5)⁻¹) := by
  simp only [mul_inv_rev,← inv_pow]
  exact (h.invDist.pow 5).mul h.invMass

lemma linear : Path R τ false n (fun i x => a i x / (M i x * (d i x)^5)) := by
  simp only [div_eq_mul_inv]
  exact h.eigen.mul h.inverse_span

lemma params : Path R τ false n (fun i x =>
    scaled (d i x) (M i x) (a i x) (T i x) (v i x) (e i x) (l i x)) :=
  (h.core.prod h.noise.bounded).prod h.linear

end Inputs
end Corner.Mixed
