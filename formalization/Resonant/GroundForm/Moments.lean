module
public import Resonant.GroundForm.Tensor

@[expose] public noncomputable section
namespace Corner.GroundForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T U : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand 
variable {F G : Strip.Field} {d₁ d₂ : ℝ → ℂ} {U V : Line} {p₀ : Plane} {y₁ y₂ : Meridian.H}

def height (k : ℕ) (z : ℝ) := (1+|z|)^k

lemma height_pos (k : ℕ) (z : ℝ) : 0 < height k z := by unfold height; positivity

def coefficient (S : Scale) (i : Axis) (k : ℕ) :=
  ∫ z, (height k z * radial S i z)^2

def gain (S : Scale) (k : ℕ) :=
  1 + ∑ i : Axis, Real.sqrt (coefficient S i k)

lemma gain_pos (S : Scale) (k : ℕ) : 0 < gain S k := by unfold gain; positivity

lemma gain_le (S : Scale) (k : ℕ) (i : Axis) :
    coefficient S i k ≤ (gain S k)^2 := by
  have he := Finset.single_le_sum (f := fun j => Real.sqrt (coefficient S j k))
    (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ i)
  have hl : Real.sqrt (coefficient S i k) ≤ gain S k :=
    he.trans (le_add_of_nonneg_left zero_le_one)
  exact (Real.sqrt_le_iff.mp hl).2

lemma radial_int (S : Scale) (i : Axis) (k : ℕ) :
    Integrable (fun z => (height k z * radial S i z)^2) := by
  have hu : Decay.Exponential (radial S i) := by
    unfold radial
    split
    · simpa using (S.L.tail 0).exponential 1
    simpa using (S.L.tail 0).exponential 0
  have hp : PolynomialGrowth (height k) := ⟨1,one_pos,k,fun z => by
    rw [one_mul,abs_of_pos (height_pos k z)]; exact le_rfl⟩
  have hc : Continuous (height k) := by unfold height; fun_prop
  exact ((hu.swap hp).pow (by decide : 0 < 2)).int
    ((hc.mul (radial_ok S i).reg.continuous).pow 2)

lemma circle_int (hd : Carrier.Circular d₁) :
    Integrable (fun x => ‖d₁ x‖^2) circleMeasure :=
  (hd.smooth.continuous.norm.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self

lemma circle_mass (hr : Rep y₁ (tensor (S.L.φ 0) d₁)) :
    (∫ x, ‖d₁ x‖^2 ∂circleMeasure) = ‖y₁‖^2 := by
  rw [← hr.mass_eq,Meridian.mass,meridianMeasure]
  have he : sqFn (tensor (S.L.φ 0) d₁) =
      fun p : Plane => (S.L.φ 0 p.1)^2 * ‖d₁ p.2‖^2 := by
    funext p
    simp only [sqFn,tensor,axial,Meridian.angular,Pi.mul_apply,norm_mul,mul_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [he,integral_prod_mul (fun z => (S.L.φ 0 z)^2) (fun x => ‖d₁ x‖^2),
    (S.L.mode 0).2.2.1,one_mul]

end Corner.GroundForm
