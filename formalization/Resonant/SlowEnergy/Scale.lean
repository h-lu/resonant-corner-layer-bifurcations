module
public import Resonant.SlowSpan.Target

@[expose] public noncomputable section
namespace Corner.SlowEnergy
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}
open Strip
open Rungs (Ground weight_nn)
open Words (cell comm slope)
variable {I J : Axis} {F G : Strip.Field} {q s D : ℝ} {p : Plane}

/-- Scale the angular derivatives by the sixth power of this root. -/
def root (h : ℝ) := h^(1/10:ℝ)

lemma root_pos (hh : 0 < h) : 0 < root h := Real.rpow_pos_of_pos hh _
lemma root_power (hh : 0 ≤ h) : root h ^ 10 = h := by
  rw [root,← Real.rpow_mul_natCast hh]
  norm_num

lemma root_zero : Tendsto root (𝓝[>] 0) (𝓝 0) := by
  unfold root
  simpa [Real.zero_rpow (by norm_num : (1/10:ℝ) ≠ 0)] using
    (Azimuth.small.rpow_const (.inr (by norm_num : (0:ℝ) ≤ 1/10)))

lemma small : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < root h ∧ root h ≤ 1 ∧ root h^10 = h ∧
    root h^8 ≤ 1/4 := by
  filter_upwards [eventually_mem_nhdsWithin,root_zero.eventually (ge_mem_nhds one_pos),
    (root_zero.pow 8).eventually (ge_mem_nhds (by norm_num : (0:ℝ)^8 < 1/4))]
    with h hh ht hp
  change 0 < h at hh
  exact ⟨root_pos hh,ht,root_power hh.le,hp⟩

def size (S : Scale) (M : Cylinder) (h : ℝ) (f : Wave) :=
  if hf : rapidWave f then Real.sqrt (Rungs.weight M h (Meridian.lift S hf)) /
    Real.sqrt period else 0

lemma size_nn (S : Scale) (M : Cylinder) (h : ℝ) (f : Wave) : 0 ≤ size S M h f := by
  unfold size
  split <;> positivity

lemma size_eq (S : Scale) (M : Cylinder) (h : ℝ) (hf : rapidWave f) :
    size S M h f = Real.sqrt (Rungs.weight M h (Meridian.lift S hf)) / Real.sqrt period :=
  dite_eq_left hf

lemma size_sq (S : Scale) (M : Cylinder) (h : ℝ) (hf : rapidWave f) :
    (size S M h f)^2 = Rungs.weight M h (Meridian.lift S hf) / period := by
  rw [size_eq _ _ _ hf,div_pow,Real.sq_sqrt (weight_nn ..),Real.sq_sqrt Meridian.positive.le]

lemma wave_le (S : Scale) (M : Cylinder) (h : ℝ) (hf : rapidWave f) :
    waveNorm f ≤ size S M h f := by
  rw [size_eq _ _ _ hf,(show Rep (Meridian.J S.A (Meridian.lift S hf)) f from (lifted S hf).val).normalized]
  exact div_le_div_of_nonneg_right ((Real.le_sqrt (norm_nonneg _) (weight_nn ..)).mpr
    (GroundBand.mass_weight ..)) (Real.sqrt_nonneg _)

lemma vertical (S : Scale) (M : Cylinder) (h : ℝ) (hf : rapidWave f) :
    waveNorm (dz f) ≤ size S M h f := by
  have hv : Rep (Meridian.Z S.A (Meridian.lift S hf)) (dz f) := (lifted S hf).z
  rw [size_eq _ _ _ hf,hv.normalized]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [Real.le_sqrt (norm_nonneg _) (weight_nn ..),Rungs.weight_eq]
  exact le_trans (le_trans (le_add_of_nonneg_left (by positivity))
    (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity))

end Corner.SlowEnergy
