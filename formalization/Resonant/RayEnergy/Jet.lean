module
public import Resonant.RayEnergy.Ray

@[expose] public noncomputable section
namespace Corner.RayEnergy
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : Cluster.System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {R R' L L₀ : ℝ}


namespace RealPath

lemma zero (P : Cluster.System B k) (r : ℝ) (ξ : E k) :
    sourceJet P r ξ 0 = P.error + waveJet P r ξ 0 ^ 2 := by
  simp [sourceJet,waveJet,forcing]

variable (H : RealPath P₀ r ξ)
include H

lemma formula (hn : 0 < n) :
    sourceJet P₀ r ξ n = ∑ i ∈ Finset.range (n+1),
      n.choose i * waveJet P₀ r ξ i * waveJet P₀ r ξ (n-i) := by
  unfold sourceJet forcing
  rw [iteratedDeriv_const_add hn]
  simp_rw [sq]
  exact iteratedDeriv_fun_mul (H.regular.of_le (by simp)) (H.regular.of_le (by simp))

lemma first :
    sourceJet P₀ r ξ 1 = (2:ℝ) • (waveJet P₀ r ξ 0 * waveJet P₀ r ξ 1) := by
  rw [H.formula (by decide),two_smul]
  simp [Finset.sum_range_succ,mul_comm]

lemma second :
    sourceJet P₀ r ξ 2 =
      (2:ℝ) • (waveJet P₀ r ξ 1 ^ 2 + waveJet P₀ r ξ 0 * waveJet P₀ r ξ 2) := by
  rw [H.formula (by decide),two_smul]
  norm_num [Finset.sum_range_succ,Nat.choose]
  ring

lemma third :
    sourceJet P₀ r ξ 3 = (6:ℝ) • (waveJet P₀ r ξ 1 * waveJet P₀ r ξ 2) +
      (2:ℝ) • (waveJet P₀ r ξ 0 * waveJet P₀ r ξ 3) := by
  rw [H.formula (by decide),two_smul]
  norm_num [Finset.sum_range_succ,Nat.choose]
  rw [show (6:ℝ) = 2+2+2 by norm_num,add_smul,add_smul,two_smul]
  ring

end RealPath

end Corner.RayEnergy
