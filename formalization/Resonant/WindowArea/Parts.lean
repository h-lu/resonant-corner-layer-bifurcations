module
public import Resonant.WindowArea.Polar

@[expose] public noncomputable section
namespace Corner.WindowArea
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {Y : Cylinder} {L : Levels} {ψ : Traveling}
    {N k n m j i M : ℕ} {a b c r s t C A B H p θ ε δ ρ η h x y D : ℝ}
    {d : Data N} {U : Family N} {f : Field N} {σ : Bool}
open Centers MeanWindow SingularPatch
open scoped ENNReal
open WindowGap
variable {ι X : Type} {I : Set ℝ} {V : ι → Set ℝ} {R : ℝ} {z : ℕ → ℕ → ℝ}
open WindowSum
variable {S : Scheme v Y L p} {T C₀ : ℝ} {gen : Bool} {K : Set ℝ}
open WindowRate
open scoped Real
variable {q : ℝ × ℝ → ℝ≥0∞} {w : ℝ≥0∞}

lemma skip (hv : Calibrated v) (q : ℝ × ℝ → ℝ≥0∞) :
    ((∫⁻ z in arc v 0 (π/6), integrand q z) +
      (∫⁻ z in arc v (π/6) (π/3), integrand q z)) +
      (∫⁻ z in arc v (π/3) (π/2), integrand q z) ≤ ∫⁻ z, q z := by
  have hm : Disjoint (arc v 0 (π/6)) (arc v (π/6) (π/3)) :=
    disjoint_left.mpr fun _ ha hb => ha.2.2.not_ge hb.2.1.le
  have ht : Disjoint (arc v 0 (π/6) ∪ arc v (π/6) (π/3)) (arc v (π/3) (π/2)) := by
    apply disjoint_left.mpr
    rintro z (hz|hz) hy <;> linarith [hz.2.2,hy.2.1,Real.pi_pos]
  rw [← lintegral_union arc_mem hm,← lintegral_union arc_mem ht,← lintegral_comp_polarCoord_symm]
  exact lintegral_mono_set (union_subset (union_subset
    (subset hv le_rfl (by linarith [Real.pi_pos]))
    (subset hv (by positivity) (by linarith [Real.pi_pos]))) (subset hv (by positivity) le_rfl))

lemma thirds (hv : Calibrated v)
    (h₁ : ∀ r ∈ ringRange v, ∀ t ∈ Ioo 0 (π/6), 4*w ≤ q (r*Real.cos t,r*Real.sin t))
    (h₂ : ∀ r ∈ ringRange v, ∀ t ∈ Ioo (π/6) (π/3), 2*w ≤ q (r*Real.cos t,r*Real.sin t))
    (h₃ : ∀ r ∈ ringRange v, ∀ t ∈ Ioo (π/3) (π/2), 4*w ≤ q (r*Real.cos t,r*Real.sin t)) :
    ENNReal.ofReal (3*v.a/8) * (10*w) * ENNReal.ofReal (π/6) ≤ ∫⁻ z, q z := by
  refine le_trans ?_ (skip hv q)
  apply le_trans _ (add_le_add (add_le_add (compare hv h₁) (compare hv h₂)) (compare hv h₃))
  rw [sub_zero,show π/3-π/6 = π/6 by ring,show π/2-π/3 = π/6 by ring]
  exact le_of_eq (by ring)

lemma product (hv : Calibrated v) (hρ : 0 < Y.ρ) :
    ENNReal.ofReal (3*v.a/8) * factor Y * ENNReal.ofReal (π/2) =
      ENNReal.ofReal (3*π*v.a/(16*Y.ρ)) := by
  have h := hv.a_pos
  rw [factor,← ENNReal.ofReal_inv_of_pos hρ,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma weighted (hv : Calibrated v) (hρ : 0 < Y.ρ) :
    ENNReal.ofReal (3*v.a/8) * (10*factor Y) * ENNReal.ofReal (π/6) =
      ENNReal.ofReal (5*π*v.a/(8*Y.ρ)) := by
  have h := hv.a_pos
  rw [factor,← ENNReal.ofReal_inv_of_pos hρ,
    show (10:ℝ≥0∞) = ENNReal.ofReal 10 by norm_num,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end Corner.WindowArea
