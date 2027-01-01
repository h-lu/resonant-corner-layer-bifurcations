module
public import Resonant.Cluster.Differential
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
def energy (s : ℝ) (p : X B) (w v : X B) :=
  s^2 * (pair B w v / 2 + pair B p w + pair B (w^2) w / 3)

lemma energy_diff {P : E k → X B} (hw : HasFDerivAt W Z ξ)
    {Q : Frame B k} (hp : HasFDerivAt P Q ξ) (s : ℝ) (p : X B) (η : E k) :
    fderiv ℝ (fun x => energy s p (W x) (P x)) ξ η =
      s^2 * ((pair B (W ξ) (Q η) + pair B (Z η) (P ξ))/2 + pair B p (Z η) +
        (pair B (W ξ ^ 2) (Z η) + pair B (twice (W ξ) (Z η)) (W ξ))/3) := by
  have h₁ := ((pair B).hasFDerivAt.comp ξ hw).clm_apply hp
  have h₂ := (pair B p).hasFDerivAt.comp ξ hw
  have h₃ := ((pair B).hasFDerivAt.comp ξ (d_square hw)).clm_apply hw
  have hh := (((h₁.const_smul (2:ℝ)⁻¹).add h₂).add
    (h₃.const_smul (3:ℝ)⁻¹)).const_smul (s^2)
  simp only [energy,div_eq_inv_mul]
  exact DFunLike.congr_fun hh.fderiv η

lemma twice_pair (w v : X B) :
    pair B (twice w v) w = 2 * pair B (w^2) v := by
  rw [twice_apply,map_smul,smul_apply,smul_eq_mul,pair_mul,← sq,Folds.pair_comm]

lemma image_pair (β : Weight B) (T : Frame B k) (hs : s ≠ 0) (ξ : E k) (v : X B) :
    s^2 * pair B (image β T s ξ) v = ⟪ξ,take β T s v⟫ := by
  change s^2 * pair B (β.density * put T s ξ) v = _
  rw [← β.mass_left,put_apply,map_smul,smul_apply,smul_eq_mul,adjoint,take_apply,
    real_inner_smul_right,sq,← mul_assoc,mul_assoc s s,mul_inv_cancel₀ hs,mul_one]

lemma GraphAt.gradient (H : GraphAt β h u T s p W G ξ) :
    G ξ = _root_.gradient (fun x => energy s p (W x) (action β T s p W G x)) ξ := by
  apply ext_inner_right ℝ
  intro η
  rw [inner_gradient_left,energy_diff H.wave.hasFDerivAt H.derivative,sub_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,twice_pair]
  have h₁ := (H.differentiate η).symm H.acts H.pos
  rw [Folds.pair_comm (image _ _ _ _ - _)] at h₁
  rw [h₁,Folds.pair_comm (fderiv ℝ W ξ η),action,map_sub,sub_apply,map_add (pair B),add_apply]
  have he := image_pair β T H.unit (G ξ) (fderiv ℝ W ξ η)
  rw [H.extract] at he
  rw [← he]
  ring


end Corner.Cluster
