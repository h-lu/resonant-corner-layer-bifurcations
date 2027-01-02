module
public import Resonant.Reflecting.Arc

@[expose] public noncomputable section
namespace Corner.Reflecting
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}

structure Vertex (p : Field N) (x : E N) (C : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 p x
  lower : 1 ≤ p x
  upper : p x ≤ 3
  gradient : ‖fderiv ℝ p x‖ ≤ C
  laplacian : |Lap p x| ≤ C

def shift (x : E N) (L : E N ≃ₗᵢ[ℝ] E N) (f : Field N) : Field N := fun z => f (x+L z)

lemma shifted (hf : ContDiffAt ℝ 2 f x) (L : E N ≃ₗᵢ[ℝ] E N) :
    ContDiffAt ℝ 2 (shift x L f) 0 :=
  (show ContDiffAt ℝ 2 f (x+L 0) by simpa).comp (f := fun z => x+L z) 0
    (contDiffAt_const.add L.contDiff.contDiffAt)

lemma Vertex.shifted (hp : Vertex p x C) (L : E N ≃ₗᵢ[ℝ] E N) :
    Vertex (shift x L p) 0 C := by
  have he : Lap (shift x L p) 0 = Lap p x := Zoom.lap_affine L hp.smooth
  refine ⟨Reflecting.shifted hp.smooth L,by simpa [shift] using hp.lower,
    by simpa [shift] using hp.upper,?_,by rw [he]; exact hp.laplacian⟩
  have hh := (L.hasFDerivAt (x := 0)).const_add x
  have h₀ : DifferentiableAt ℝ p (x+L 0) := by simpa using hp.smooth.differentiableAt (by simp)
  have hd := (h₀.hasFDerivAt.comp 0 hh).fderiv
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hp.gradient)
  intro v
  change ‖fderiv ℝ (p ∘ fun z => x+L z) 0 v‖ ≤ _
  rw [hd]
  change ‖fderiv ℝ p (x+L 0) (L v)‖ ≤ _
  rw [map_zero,add_zero]
  exact (ContinuousLinearMap.le_opNorm ..).trans (by rw [L.norm_map]; gcongr; exact hp.gradient)

lemma bend (ha : ‖a‖ = 1) (hr : 0 ≤ r) (hs : r ≤ ρ) (hρ : ρ ≤ 1) (ht : C*ρ ≤ 1/10)
    (hp : Vertex p 0 C) :
    Lap (curve ρ r a * p) 0 ≤ -4 := by
  have hC := (norm_nonneg _).trans hp.gradient
  have h₀ := hr.trans hs
  have hv := (Travel.cross_le (curve ρ r a) p 0).trans (mul_le_mul (curve_grad ha hr hs)
    hp.gradient (norm_nonneg _) (by positivity))
  have hq := arc_upper hr hs
  have hu : 0 ≤ arc ρ r := (by positivity : 0 ≤ 3*ρ*r).trans (arc_lower hr hs)
  have hl : arc ρ r * Lap p 0 ≤ 4*ρ*C := mul_le_mul_of_nonneg_right
    (hq.trans (by nlinarith)) hC |>.trans' (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans hp.laplacian) hu)
  rw [Locality.prod_lap (curve_smooth _ _ _).contDiffAt hp.smooth,curve_zero,curve_lap ha]
  linarith [hp.lower,(le_abs_self _).trans hv]

end Corner.Reflecting
