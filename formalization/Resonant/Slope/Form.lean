module
public import Resonant.Fast.Result
public import Resonant.Control.Limit

@[expose] public noncomputable section
namespace Corner.Slope
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}

def coefficient (B : Base N) (p : Pulses N) (A₀ : Past N)
    (Ξ : ℕ → Controls → ScalarChart N) (i : ℕ) (r : Controls) (u w : X B) :=
  deriv (massD B (Ξ i r).toRealChart) 0 * pair B (vectorAt B Ξ i r) u +
    massD B (Ξ i r).toRealChart 0 *
      (pair B (Drift.velocity B Ξ i r) u + pair B (vectorAt B Ξ i r) w) +
    deriv (Ξ i r).b 0 * Corner.Complement.weighted B (vectorAt B Ξ i r)
      (reducedAt B p A₀ Ξ i r u)

lemma add (u w u' w' : X B) :
    coefficient B p A₀ Ξ i r₀ (u+u') (w+w') =
      coefficient B p A₀ Ξ i r₀ u w + coefficient B p A₀ Ξ i r₀ u' w' := by
  simp only [coefficient,Corner.Complement.weighted,map_add]
  ring

lemma sub (u w u' w' : X B) :
    coefficient B p A₀ Ξ i r₀ (u-u') (w-w') =
      coefficient B p A₀ Ξ i r₀ u w - coefficient B p A₀ Ξ i r₀ u' w' := by
  simp only [coefficient,Corner.Complement.weighted,map_sub]
  ring

lemma smul (u w : X B) (c : ℝ) :
    coefficient B p A₀ Ξ i r₀ (c • u) (c • w) = c * coefficient B p A₀ Ξ i r₀ u w := by
  simp only [coefficient,Corner.Complement.weighted,map_smul,smul_eq_mul]
  ring

def slow (B : Base N) (p : Pulses N) (i : ℕ) := restrict B (slowSource p i)

def trial (B : Base N) (p : Pulses N) (i : ℕ) (r : Controls) :=
  ((p.H i)^p.D₀ * (r i).1) • Fast.drive B p i - (r i).2 • slow B p i

lemma trial_eq (i : ℕ) (r : Controls) :
    coefficient B p A₀ Ξ i r (trial B p i r) (trial B p i r) =
      ((p.H i)^p.D₀ * (r i).1) * Fast.bracket B p A₀ Ξ i r -
      (r i).2 * coefficient B p A₀ Ξ i r (slow B p i) (slow B p i) := by
  rw [trial,sub,smul,smul]
  rfl

lemma fst_rate (H : ℕ → ℝ) : Rate H (fun i r => (r i).1) 0 := by
  refine ⟨1,one_pos,Eventually.of_forall fun i => ?_⟩
  rw [Real.rpow_zero,mul_one]
  exact Bound.real.mpr (PulsePrep.coords i).1

lemma snd_rate (H : ℕ → ℝ) : Rate H (fun i r => (r i).2) 0 := by
  refine ⟨1,one_pos,Eventually.of_forall fun i => ?_⟩
  rw [Real.rpow_zero,mul_one]
  exact Bound.real.mpr (PulsePrep.coords i).2


end Corner.Slope
