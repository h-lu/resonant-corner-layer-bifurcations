module
public import Resonant.ShapePlace.Rays

@[expose] public noncomputable section
namespace Corner.ShapePlace
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {D : Set (E 3)} {U : Family 3} {A : Coeff 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ}

open ShapeTaylor (trunc trunc_at)

lemma dilated {f : Line} (hf : ContDiffAt ℝ ∞ f 0) (s : ℝ) (j : ℕ) :
    Limit j (fun h => f (h*s) - ∑ i ∈ Finset.range (j+1),
      (h*s)^i * iteratedDeriv i f 0 / i.factorial) 0 := by
  have hs : ContDiffAt ℝ ∞ (fun h => f (s*h)) 0 := by
    rw [← mul_zero s] at hf
    exact hf.comp (f := fun h => s*h) 0 (contDiffAt_const.mul contDiffAt_id)
  apply (taylor hs j).congr
  filter_upwards with h
  rw [mul_comm s h,poly]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Control.scale_center,smul_eq_mul,mul_pow,mul_assoc]

namespace Realization
variable (H : Realization P ρ d g)
include H

lemma mean (s x φ : ℝ) (j : ℕ) :
    Limit j (fun h => read (Lap d.p) d P ρ g x φ (h*s) -
      trunc (j+1) (pterm P) (ρ,x) s h) 0 := by
  have hs : Smooth d.closed (Lap d.p) := fun _ hy => Zoom.lap_inf (H.geom.mean_smooth _ hy)
  apply (dilated (H.regular x φ hs) s j).congr
  filter_upwards with h
  rw [← p_sum]
  simp only [(H.read_jets _ x φ).2,ShapeAngle.pull,Function.comp_apply]

lemma source (s x φ : ℝ) (j : ℕ) :
    Limit j (fun h => read d.q d P ρ g x φ (h*s)/h -
      trunc (j+1) (qterm P) (ρ,x) s h) 0 := by
  have hs : Smooth d.closed d.q := H.geom.gap_smooth
  apply (dilated (H.regular x φ hs) s (j+1)).div.congr
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  have hz : iteratedDeriv 0 (read d.q d P ρ g x φ) 0 = 0 :=
    (H.read_jets _ x φ).1.trans (data H.family H.inside x).1
  rw [sub_div,Finset.sum_range_succ',hz,mul_zero,zero_div,add_zero,Finset.sum_div,← q_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [(H.read_jets _ x φ).1]
  simp only [ShapeAngle.pull,Function.comp_apply,mul_pow,pow_succ]
  field_simp

end Realization

end Corner.ShapePlace
