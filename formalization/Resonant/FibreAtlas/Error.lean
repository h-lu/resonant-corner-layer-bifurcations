module
public import Resonant.FibreAtlas.Glue
public import Resonant.FibrePull.Local

@[expose] public noncomputable section
namespace Corner
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open JetPull OrthogonalTube TubeChart Away
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}



lemma TubeChart.AxialAssembly.error (A : AxialAssembly ν δ Γ U P₀ 𝓜 β)
    (j) (hw : JetPull.Tube R₀ w₀) :
    Cost R₀ true (fun i => miss δ U (𝓜 j) (tube δ (P₀ j)) (R₀.h i) (w₀ i)) := by
  intro K
  filter_upwards [hw,R₀.down.eventually ((A.sector j).agreement K)] with i hi he
  rw [Real.norm_eq_abs]
  exact he _ hi _ _

lemma FibreVolume.factor (N : ℕ) (R : Regime ι) :
    Cost R false (fun i => density N (R.h i)) := by
  apply ((Cost.const R ((period^(N-1))⁻¹)).mul (FibreBase.invPow R 1)).congr
  filter_upwards with i
  simp [density,mul_comm]

lemma FibreVolume.norming_cost (k j : ℕ) (R : Regime ι) :
    Cost R false (fun i => norming k j (R.h i)) := by
  simp only [norming,div_eq_mul_inv]
  exact (factor _ R).mul (Cost.const R _)

end Corner
