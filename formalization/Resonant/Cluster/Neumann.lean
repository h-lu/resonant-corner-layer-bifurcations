module
public import Resonant.Cluster.RealChart
public import Resonant.Cluster.Reference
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
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}

lemma one_mul (hu : One u) (hv : One v) : One (u*v) := by
  obtain ⟨f,hf,he⟩ := hu
  obtain ⟨g,hg,hk⟩ := hv
  refine ⟨f*g,fun x hx => (hf _ hx).mul (hg _ hx),fun x => ?_⟩
  rw [Pi.mul_apply,ContinuousMap.mul_apply,he x,hk x]

lemma one_smul (hu : One u) (s : ℝ) : One (s • u) := by
  obtain ⟨_,hf,he⟩ := hu
  exact ⟨_,fun _ hx => contDiffAt_const.smul (hf _ hx),he.smul s⟩

lemma Weight.one (β : Weight B) : One β.density := by
  have h : One β.inv := ⟨fun x => (β.field x)⁻¹,
    fun _ hx => ((β.smooth _ hx).inv (β.pos _ hx).ne').of_le (by simp),fun _ => rfl⟩
  exact one_mul h h

namespace AtSystem
variable (H : AtSystem β U c h u p I T D a s P₀)
include H

lemma neumann (ha : Acts h u w q) (hq : One q)
    (hf : Smooth B.d.closed f) (he : Realizes B f w) : ClassicalField B.d f := by
  obtain ⟨g,hg,hp⟩ := hq
  obtain ⟨_,hv,hw,_⟩ := ha.classical H.selected.gap.pos H.reg H.base hg hp
  exact Isolate.field_congr hv (Realizes.eq hw he) fun _ hx => (hf _ hx).of_le (by simp)

lemma invariant (ξ : E k) : Acts h u (P₀.frame ξ) (β.density * P₀.frame (P₀.block ξ)) := by
  rw [H.eq]
  exact H.selected.inv.put s ξ

lemma one_frame (ξ : E k) : One (P₀.frame ξ) := (H.invariant ξ).one H.selected.gap.pos

lemma mode_field (hf : Smooth B.d.closed f) (he : Realizes B f (P₀.frame ξ)) :
    ClassicalField B.d f :=
  H.neumann (H.invariant ξ) (one_mul β.one (H.one_frame _)) hf he

lemma one_error (ht : Crossing.At B U h) : One p :=
  ⟨_,fun _ hx => (Isolate.joint_slice (RankOne.residual_joint ht hx)).of_le (by simp),H.err⟩

lemma part_field {v₀ q₀ : X B} {η₀ ξ₀ : E k}
    (ha : BlockEq β h u T s v₀ q₀ ξ₀ η₀) (hq : One q₀)
    (hf : Smooth B.d.closed f) (he : Realizes B f (v₀ - P₀.frame ξ₀)) :
    ClassicalField B.d f := by
  have hm : put T s = P₀.frame := by rw [H.eq]; rfl
  have hh := ha.2
  rw [hm] at hh
  exact H.neumann (hh.sub (H.invariant ξ₀)) (((one_mul β.one (H.one_frame _)).sub hq).sub
    (one_mul β.one (H.one_frame _))) hf he
end AtSystem



lemma AtSystem.classicalC (H : AtSystem β U c h u p I T D a s P₀)
    (ht : Crossing.At B U h) (hg : P₀.Good r ζ)
    (hf : ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞ φ₁ x)
    (he : RealizesC B φ₁ (P₀.zC r ζ)) : RealizedC B φ₁ (P₀.zC r ζ) := by
  obtain ⟨hr,hi⟩ := system_complex H.selected.gap H.nz H.eq hg
  have hu := hr.2.one H.selected.gap.pos
  have hv := hi.2.one H.selected.gap.pos
  have h₁ := he.re
  have h₂ := he.im
  rw [System.zC,map_sub,System.liftC,RealForm.re_extend] at h₁
  rw [System.zC,map_sub,System.liftC,RealForm.im_extend] at h₂
  refine ⟨he,H.part_field hr ?_ (fun x hx => Complex.reCLM.contDiff.contDiffAt.comp x (hf x hx)) h₁,
    H.part_field hi ?_ (fun x hx => Complex.imCLM.contDiff.contDiffAt.comp x (hf x hx)) h₂⟩
  · rw [re_sq,sq,sq]
    exact (H.one_error ht).add ((one_mul hu hu).sub (one_mul hv hv))
  · rw [im_sq]
    exact one_smul (one_mul hu hv) 2


end Corner.Cluster
