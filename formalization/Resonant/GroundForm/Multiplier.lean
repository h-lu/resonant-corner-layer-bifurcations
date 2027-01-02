module
public import Resonant.GroundForm.Moments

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

def Sized (F : Strip.Field) (k : ℕ) (c : ℝ) := ∀ p, |F p| ≤ c * height k p.1

lemma pointwise (hF : Sized F k c) (S : Scale) (i : Axis) (d : ℝ → ℂ) (p : Plane) :
    sqFn (asWave F * tensor (radial S i) d) p ≤
      c^2 * ((height k p.1 * radial S i p.1)^2 * ‖d p.2‖^2) := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (hF p) 2
  simp only [sqFn,Pi.mul_apply,asWave,tensor,axial,Meridian.angular,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow]
  rw [sq_abs (radial S i _)]
  apply le_trans (mul_le_mul_of_nonneg_right he (by positivity))
  exact le_of_eq (by ring)

lemma multiply_bound (hd : Carrier.Circular d₁)
    (hr : Rep y₁ (tensor (radial S i) d₁)) (hu : Rep y₂ (tensor (S.L.φ 0) d₁))
    (hg : Good F) (hF : Sized F k c) (hc : 0 ≤ c) :
    ‖mult F y₁‖ ≤ c * gain S k * ‖y₂‖ := by
  have hp := gain_pos S k
  apply le_of_sq_le_sq _ (by positivity)
  have he := hg.rep hr
  rw [← he.mass_eq]
  refine (integral_mono (sq_int he.mem)
    (((radial_int S i k).mul_prod (circle_int hd)).const_mul (c^2))
    (pointwise hF S i d₁)).trans ?_
  rw [integral_const_mul]
  change c^2 * (∫ p : Plane, (height k p.1 * radial S i p.1)^2 * ‖d₁ p.2‖^2
    ∂volume.prod circleMeasure) ≤ _
  rw [integral_prod_mul (fun z => (height k z * radial S i z)^2) (fun x => ‖d₁ x‖^2),
    circle_mass hu,← mul_assoc,mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gain_le S k i) (sq_nonneg _)) (sq_nonneg _)

def baseSlot (i : Axis) : Axis := if i = 2 then 2 else 0

lemma same_weight (h : ℝ) (i : Axis) : FlatForm.wt h (baseSlot i) = FlatForm.wt h i := by
  fin_cases i <;> rfl

lemma first_bound (hf : f ∈ GroundBand.first S)
    (hg : Good F) (hF : Sized F k c) (hc : 0 ≤ c) (i : Axis) :
    ‖mult F (slot S i f)‖ ≤ c * gain S k * ‖slot S (baseSlot i) f‖ := by
  obtain ⟨d,hd,hr⟩ := separated hf
  apply multiply_bound (i := i) _ (tensor_slot hd hr i) _ hg hF hc
  · unfold circle
    split
    · exact hd.first
    exact hd
  · have he := tensor_slot hd hr (baseSlot i)
    simpa only [show radial S (baseSlot i) = S.L.φ 0 by fin_cases i <;> rfl,
      show circle d (baseSlot i) = circle d i by fin_cases i <;> rfl] using he

end Corner.GroundForm
