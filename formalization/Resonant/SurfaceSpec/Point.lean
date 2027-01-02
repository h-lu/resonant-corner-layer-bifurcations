module
public import Resonant.SurfaceSpec.Minimax

@[expose] public noncomputable section
namespace Corner.SurfaceSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}

namespace DataSet
variable (s : DataSet B a V ρ)
include s

lemma identify (hξ : ⇑(B.J ξ) =ᵐ[μ B] f) (hf : C2 B.D f) : B.Reads ξ f := by
  obtain ⟨ζ,hζ⟩ := B.read hf
  have ht : B.J ξ = B.J ζ := Lp.ext (hξ.trans hζ.2.1.symm)
  rwa [s.inj (show s.K ξ = s.K ζ from congrArg s.M ht)]

lemma point (hξ : B.Reads ξ f) : s.Eigen l ξ ↔
    ∀ y ∈ B.D, op B.d a V f y = l * ρ y * f y := by
  let g := op B.d a V f
  let q := fun y => l * ρ y * f y
  have hg := s.cont_op hξ.1
  have hq : ContinuousOn q B.D := (continuousOn_const.mul s.hw).mul hξ.1.cont
  let F := (Surface.mem B.hd B.label hg).toLp _
  let P := (Surface.mem B.hd B.label hq).toLp _
  have hF : ⇑F =ᵐ[μ B] g := MemLp.coeFn_toLp _
  have hP : ⇑P =ᵐ[μ B] q := MemLp.coeFn_toLp _
  have he : s.Eigen l ξ ↔ ∀ ζ : B.space, ⟪F,B.J ζ⟫ = ⟪P,B.J ζ⟫ := by
    apply forall_congr'
    intro ζ
    rw [s.left hξ,s.mass (ξ := ξ) (ζ := ζ) hξ.2.1 EventuallyEq.rfl,
      pair (B := B) hF (v := B.J ζ) EventuallyEq.rfl,
      pair (B := B) hP (v := B.J ζ) EventuallyEq.rfl]
    simp only [surfacePair,q,g,Pi.mul_apply,mul_assoc,integral_const_mul]
  rw [he]
  constructor
  · intro ht
    have hm : F = P := by
      apply ext_inner_right ℝ
      intro z
      refine closure_minimal ?_ (isClosed_eq
        (show Continuous (fun z => ⟪F,z⟫) from continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id)) (B.dense_J z)
      rintro _ ⟨ζ,rfl⟩
      exact ht ζ
    exact fun _ hy => Surface.eq_of_ae B.hd B.label hg hq
      (hF.symm.trans (hm.symm ▸ hP)) hy
  intro ht ζ
  have hm : F = P := by
    apply Lp.ext
    refine hF.trans (EventuallyEq.trans ?_ hP.symm)
    filter_upwards [ae_restrict_mem B.measurable] with y hy using ht y hy
  rw [hm]

end DataSet

end Corner.SurfaceSpec
