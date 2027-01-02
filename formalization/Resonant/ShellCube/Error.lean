module
public import Resonant.ShellCube.Compare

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


lemma power (hk : 6*N+10 ≤ k) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      L*h^k * (a/h^(3*N) + a/h^(3*N) + b/h^(3*N)) ≤ h^(3*(N-1)) := by
  filter_upwards [little (show 3*(N-1)+3*N < k by omega)
    (show 0 < L*(a+a+b) by positivity) one_pos,RefBuild.small] with h he hp
  rw [← add_div,← add_div,← mul_div_assoc,div_le_iff₀ (pow_pos hp.1 _)]
  rw [pow_add,one_mul] at he
  linarith only [he]

theorem error (hN : 2 ≤ N) (hk : SeedOK v N k I χ) (hL : 0 < L)
    (hu : Reference v (seeded N k I χ) (seeded N k I χ).surface U)
    (hr : Reference v (shell N) (sphere N) R) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ψ z,
      Mode (seeded N k I χ) h (U h) 0 ψ → (∃ b ≤ (1:ℝ), Mode (shell N) h (R h) b z) →
      norm₂ (shell N) (ψ-z) ≤ L*h^k →
      |cube (shell N) ψ - cube (shell N) z| ≤ h^(3*(N-1)) := by
  have hd := seed_geometry hN hk
  have ht := geometry hN
  obtain ⟨a,ha,h₁⟩ := uniform_sup hd hu
  obtain ⟨b,hb,h₂⟩ := uniform_sup ht hr
  filter_upwards [h₁,h₂,power hk.1 hL ha hb,RefBuild.small] with h hs hr he hh ψ z hm hz hc
  obtain ⟨μ,hμ,hz⟩ := hz
  have hp := hs _ _ hm zero_le_one
  have hq := hr _ _ hz hμ
  have ht' := pow_pos hh.1 (3*N)
  have h₁ := product hd (classical_cont hm.1) hm (div_pos ha ht').le hp
  have h₂ := product ht (classical_cont hm.1) hz (div_pos ha ht').le hp
  have h₃ := product ht (classical_cont hz.1) hz (div_pos hb ht').le hq
  exact (compare ht (classical_cont hm.1) (classical_cont hz.1) h₁ h₂ h₃ hc).trans he


end Corner.ShellCube
