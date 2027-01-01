module
public import Resonant.Cluster.Project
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
def image (β : Weight B) (T : Frame B k) (s : ℝ) : Frame B k :=
  (ContinuousLinearMap.mul ℝ (X B) β.density).comp (put T s)

def action (β : Weight B) (T : Frame B k) (s : ℝ) (p : X B)
    (W : E k → X B) (G : E k → E k) (ξ : E k) :=
  image β T s (G ξ) - (p + W ξ ^ 2)

structure GraphAt (β : Weight B) (h : ℝ) (u : X B) (T : Frame B k) (s : ℝ) (p : X B)
    (W : E k → X B) (G : E k → E k) (ξ : E k) : Prop where
  pos : 0 < h
  unit : s ≠ 0
  wave : DifferentiableAt ℝ W ξ
  map : DifferentiableAt ℝ G ξ
  near : ∀ᶠ η in 𝓝 ξ, BlockEq β h u T s (W η) (p+W η^2) η (G η)

namespace GraphAt
variable (H : GraphAt β h u T s p W G ξ)
include H

lemma acts : Acts h u (W ξ) (action β T s p W G ξ) := H.near.self_of_nhds.2

lemma extract (η : E k) : take β T s (fderiv ℝ W ξ η) = η := by
  have ht := (take β T s).hasFDerivAt.comp ξ H.wave.hasFDerivAt
  have he := ht.unique ((hasFDerivAt_id _).congr_of_eventuallyEq (H.near.mono fun _ hh => hh.1))
  exact DFunLike.congr_fun he η

lemma derivative :
    HasFDerivAt (action β T s p W G)
      ((image β T s).comp (fderiv ℝ G ξ) - (twice (W ξ)).comp (fderiv ℝ W ξ)) ξ :=
  ((image β T s).hasFDerivAt.comp ξ H.map.hasFDerivAt).sub
    ((d_square H.wave.hasFDerivAt).const_add p)

lemma differentiate (η : E k) :
    Acts h u (fderiv ℝ W ξ η)
      (image β T s (fderiv ℝ G ξ η) - twice (W ξ) (fderiv ℝ W ξ η)) := by
  have hl := (L (h^3) u).hasFDerivAt.comp ξ H.wave.hasFDerivAt
  have hr := ((S B).hasFDerivAt.comp ξ H.derivative).const_smul h
  have he := hl.unique (hr.congr_of_eventuallyEq (H.near.mono fun _ hh => hh.2))
  exact DFunLike.congr_fun he η

lemma tangent : Tangent β h (u+h • W ξ) T (s • fderiv ℝ W ξ) (fderiv ℝ G ξ) := by
  refine ⟨H.pos,fun η => ?_,fun η => ?_⟩
  · rw [smul_apply,map_smul]
    exact H.extract η
  have hh := ((H.differentiate η).shift (W ξ)).smul s
  rw [twice_apply,sub_add_cancel] at hh
  change Acts h _ _ (s • (β.density * put T s (fderiv ℝ G ξ η))) at hh
  rw [put_apply,← mul_smul_comm,smul_inv_smul₀ H.unit] at hh
  exact hh
end GraphAt


end Corner.Cluster
