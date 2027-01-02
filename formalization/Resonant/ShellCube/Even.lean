module
public import Resonant.ShellCube.Lift
public import Resonant.Shell.Degrees

@[expose] public noncomputable section
namespace Corner.ShellCube
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}
open Shell ShellInvariant ShellLevels RadialGround SeedEstimate
variable {χ η f g : Line} {I : ℝ} {D : Built v (0 : Field N) R} {H : Built v (seed N k I χ) U}
  {hd : Geometry ((shell N).mean p)} {hN : 2 ≤ N}
open Angular Harmonic ShellRadial
variable {S : System N h (R h) f δ} {Y W : Field N}
variable {γ ρ τ ξ β : ℝ}

variable {L K : ℝ} {τ₀ : ℕ → ℝ → ℝ} {H₀ : ℕ → ℝ}
open ShellPerturb
variable {A₀ : ℝ} {y₀ z₀ w₀ : X B}
open ShellPolar


lemma small (h₃ : 3 ≤ N) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ l : ℕ, 1 ≤ l → h*l ≤ a →
      3*h^(3*(N-1)) ≤ c/(l:ℝ)^N := by
  filter_upwards [little (show N < 3*(N-1) by omega)
    (show 0 < 3*a^N by positivity) hc,RefBuild.small] with h he hp l hl hb
  have hj : 0 < (l:ℝ) := by exact_mod_cast hl
  have hh := hp.1
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (pow_pos hh N)).mp
  have ht := pow_le_pow_left₀ (mul_nonneg hh.le hj.le) hb N
  rw [mul_pow] at ht
  linarith only [mul_le_mul_of_nonneg_left ht (pow_nonneg hh.le (3*(N-1))),he]

lemma even_lower (h₃ : 3 ≤ N) (ha : 0 < a) (hH : Down H₀)
    (hm : ∀ᶠ l in atTop, |H₀ l-a/Real.sqrt (AngularEnergy N l)| ≤ M/(l:ℝ)^3) :
    ∀ᶠ l in atTop, Even l → ∀ Y, Zonal N l Y → ∀ (R : Family N) z,
      LowestRadial R (H₀ l) Y z → 3*(H₀ l)^(3*(N-1)) ≤ cube (shell N) z := by
  obtain ⟨c,hc,hb⟩ := lower h₃
  have ht : Tendsto H₀ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hH.2.2,Eventually.of_forall hH.1⟩
  filter_upwards [hm,Shell.comparable (N := N) (by omega) ha M,ht.eventually (small h₃
    (show 0 < 2*a by positivity) hc),eventually_ge_atTop 1] with l hh hv he hl hE Y hY R z hz
  exact (he l hl (hv _ hh).2).trans (hb l hl hE _ hY R _ _ hz)


end Corner.ShellCube
