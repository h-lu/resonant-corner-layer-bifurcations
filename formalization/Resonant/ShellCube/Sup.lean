module
public import Resonant.ShellPerturb.Sequence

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


lemma small_radius (ha : 0 < a) :
    Tendsto (fun h : ℝ => a*h^3) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (ht.pow 3).const_mul a
  exact eventually_mem_nhdsWithin.mono fun _ hh => mul_pos ha (pow_pos hh _)

lemma absorb (hh : 0 < h) (ha : 0 < a) (hK : 0 < K)
    (hc : K*a*C ≤ 1/2)
    (hz : h^3 • y₀ = Folds.S B z₀) (hn : ‖emb B y₀‖ = 1) (hb : ‖z₀‖ ≤ C*‖y₀‖)
    (he : ‖Folds.S B z₀‖ ≤ K*(a*h^3)*‖z₀‖ +
      ‖emb B (Folds.S B z₀)‖ / ((a*h^3)^N * Real.sqrt (omega N))) :
    h^(3*N)*‖y₀‖ ≤ 2 / (a^N*Real.sqrt (omega N)) := by
  have hw := Outside.omega_pos N
  have hp := pow_pos hh 3
  rw [← hz,map_smul,norm_smul,norm_smul,Real.norm_of_nonneg hp.le,hn,
    show K*(a*h^3) = h^3*(K*a) by ring,mul_assoc,mul_div_assoc,← mul_add] at he
  have ht := le_of_mul_le_mul_left he hp
  have hu : ‖y₀‖ ≤ 2 * (1/((a*h^3)^N * Real.sqrt (omega N))) := by
    linarith only [ht,mul_le_mul_of_nonneg_left hb (mul_pos hK ha).le,
      mul_le_mul_of_nonneg_right hc (norm_nonneg y₀)]
  rw [mul_pow,← pow_mul,mul_one_div,le_div_iff₀ (by positivity)] at hu
  rw [le_div_iff₀ (by positivity)]
  linarith only [hu]


end Corner.ShellCube
