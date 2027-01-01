module
public import Resonant.RankOne.Representative

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


def projectedField (d : Data N) (U : Family N) (h : ℝ) (f : Field N) :=
  P d h (U h) f + residual d U h + (fun y => (f y)^2)

namespace SectionAt
variable (hs : SectionAt B U i h)
include hs

lemma classical (hg : Valid B U i h s x) (hp : Realizes B ψ (vector B U i h))
    (hψ : ClassicalField B.d ψ) (he : Realizes B f (profile B U i h s x))
    (hf : Smooth B.d.closed f) : ClassicalField B.d f := by
  let l := reducedG B U i h s x
  let g := fun y => l * ψ y - (residual B.d U h y + f y ^ 2)
  have hr : ∀ y ∈ B.d.closed, ContDiffAt ℝ 1 g y := by
    intro y hy
    have hl := joint_slice (residual_joint hs.reg hy)
    exact (contDiffAt_const.mul ((hψ.1 _ hy).of_le (by decide))).sub
      ((hl.add ((hf _ hy).pow 2)).of_le (by simp))
  have hm : Realizes B g (l • vector B U i h - (err B U h + profile B U i h s x ^ 2)) := by
    intro y
    simp only [g,hp y,hs.res y,he y,ContinuousMap.sub_apply,
      ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.add_apply,ContinuousMap.pow_apply]
  obtain ⟨w,hw,hv,_⟩ := (hs.acts hg).classical hs.reg.pos hs.reg.field
    hs.reg.spectrum.base_eq hr hm
  exact field_congr hw (Realizes.eq hv he) (fun _ hy => (hf _ hy).of_le (by simp))

lemma project (hg : Valid B U i h s x) (hp : Realizes B ψ (vector B U i h))
    (he : Realizes B f (profile B U i h s x)) (hf : ClassicalField B.d f) :
    reducedG B U i h s x = Pairing B.d ψ (projectedField B.d U h f) ∧
    ∀ y ∈ B.d.closed, projectedField B.d U h f y = reducedG B U i h s x * ψ y := by
  have ht := hs.reg.spectrum.action hf he (hs.acts hg)
  have hh : Realizes B (projectedField B.d U h f) (reducedG B U i h s x • vector B U i h) := by
    intro y
    simp only [projectedField,Pi.add_apply,ht y,he y,hs.res y,ContinuousMap.sub_apply,
      ContinuousMap.add_apply,ContinuousMap.pow_apply]
    abel
  refine ⟨?_,fun y hy => (hh ⟨y,hy⟩).trans ?_⟩
  · rw [← pair_rep hp hh,map_smul,hs.unit,smul_eq_mul,mul_one]
  · exact congrArg (reducedG B U i h s x * ·) (hp ⟨_,hy⟩).symm

end SectionAt

variable {W : ℝ × ℝ → Field N}

lemma Represents.spatial (hw : Represents B U i s W (h,x)) : Smooth B.d.closed (W (h,x)) :=
  fun y hy => (hw.2 y hy).comp (f := fun y => ((h,x),y)) y (contDiffAt_const.prodMk contDiffAt_id)

lemma analytic_rep (hg : Valid B U i h s x)
    (hw : ∀ᶠ a in 𝓝 x, Represents B U i s W (h,a)) (hy : y ∈ B.d.closed) :
    ContDiffAt ℝ ω (fun a => W (h,a) y) x := by
  refine (((Up.atVal B y).contDiff (n := ω)).contDiffAt.comp x (analytic hg).1).congr_of_eventuallyEq ?_
  filter_upwards [hw] with a ha
  exact (ha.1 ⟨_,hy⟩).trans (extn_eq _ hy).symm

end Corner.RankOne
