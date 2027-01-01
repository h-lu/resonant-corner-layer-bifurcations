module
public import Resonant.Cluster.Estimates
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
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
lemma get_cost (β : Weight B) (ht : Cost R flat F) :
    Cost R flat (fun i => get β k (F i)) := by
  have h₁ := ht.clm (Z := X B →L[ℝ] E k) (get β k)
  exact h₁

structure Regular (β : Weight B) (R : Regime ι) (H : ι → ℝ) (V : ι → X B)
    (F : ι → Frame B k) (M : ι → MatrixR k) (Λ δ : ι → ℝ) : Prop where
  sep : ∀ᶠ i in R.l, Gap β (H i) (V i) (F i) (M i) (Λ i) (δ i)
  scale : Scale R H V
  frame : Cost R false F
  block : Cost R false M
  level : Cost R false Λ
  loss : Cost R false (fun i => (δ i)⁻¹)

namespace Regular
variable (G : Regular β R H V F M Λ δ)
include G

lemma alter_cost (hw : Cost R flat W) :
    Cost R flat (fun i => alter β (F i) (M i) (Λ i) (W i)) := by
  simp only [alter_apply]
  have hg := apply_right (get_cost β G.frame) hw
  exact ((rest_cost β G.frame hw).smul G.level).add
    (apply_right G.frame ((apply_right G.block hg).sub hg))

lemma mult_cost (hw : Cost R flat W) :
    Cost R flat (fun i => mult β (H i) (V i) (F i) (M i) (Λ i) (W i)) := by
  have h₁ := hw.mul_left ((Cost.const R (1:X B)).sub G.scale.pot)
  exact h₁.add (rhs_cost β G.scale.inv (G.alter_cost hw))

lemma act (hw : Cost R flat W) :
    Cost R flat (fun i => green β (H i) (V i) (F i) (M i) (Λ i) (W i)) := by
  apply Forced.gain (G.scale.translated β G.level)
    (rhs_cost β G.scale.inv (rest_cost β G.frame hw)) _
  · filter_upwards [G.sep] with i hi
    rw [rhs_apply,forced_shift β hi.pos]
    exact hi.solves _
  apply ordinary_cost β
  have hp := (hw.mul_left (Cost.const R β.inv)).clm (emb B)
  refine Cost.of_le (hp.smul G.loss) ?_
  filter_upwards [G.sep] with i hi
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hi.margin.le)]
  exact hi.estimate _

lemma green_cost : Cost R false (fun i => green β (H i) (V i) (F i) (M i) (Λ i)) :=
  RankOne.operator_cost fun _ h => G.act h

lemma inverse_cost :
    Cost R false (fun i => (shift β (H i) (V i) (F i) (M i) (Λ i)).inverse) := by
  apply RankOne.operator_cost
  intro W hw
  have hx := ((G.mult_cost hw).mul_left (Cost.const R β.square)).smul G.scale.sq
  have hc := apply_right G.frame (apply_right (get_cost β G.frame) hx)
  exact (hw.add ((G.act hx).add hc)).congr (G.sep.mono fun _ h => h.inverse _)
end Regular


end Corner.Cluster
