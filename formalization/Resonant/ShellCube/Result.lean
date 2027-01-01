module
public import Resonant.ShellCube.Even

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


theorem splitting (h₃ : 3 ≤ N) (hv : Calibrated v) (hk : SeedOK v N k I χ) :
    Splitting v N k I χ := by
  obtain ⟨U,R,⟨H⟩,⟨D⟩,hu,hr,hf⟩ := references (by omega) hv hk
  obtain ⟨A,hA,ha,c,hc,M,hM,L,hL,he⟩ := crossing h₃ hv hk H D
  have ht : Tendsto A atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hA.2.2,Eventually.of_forall hA.1⟩
  have hp := Real.sqrt_pos.mpr hv.2.2.2.2.1
  have hl := even_lower h₃ hp hA (M := M) (he.mono fun _ h => h.1)
  refine ⟨U,R,hu,hr,hf,A,hA,ha,c,hc,M+L,by positivity,?_⟩
  filter_upwards [he,hl,ht.eventually (error (by omega) hk hL hu hr)] with l hi hl hd
  obtain ⟨hm,hn,hg,ψ,Y,z,hψ,hY,hz,hz',hb⟩ := hi
  refine ⟨hm.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)),hn,hg,
    ψ,Y,z,hψ,hY,hz,hb.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (hA.1 l).le _)),
    fun hE => ?_⟩
  change 2*A l^(3*(N-1)) ≤ cube (shell N) ψ
  linarith only [hl hE _ hY _ _ hz,(abs_le.mp (hd _ _ hψ hz' hb)).1]


end Corner.ShellCube
