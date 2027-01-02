module
public import Resonant.SurfaceSpec.Weak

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

lemma cont_op (hf : C2 B.D f) : ContinuousOn (op B.d a V f) B.D :=
  (continuousOn_const.mul (Surface.lap_cont B.hd B.label hf)).add (s.hV.mul hf.cont)

lemma left (hξ : B.Reads ξ f) (ζ : B.space) :
    s.Q ξ ζ = surfacePair B.D (op B.d a V f) (B.J ζ) := by
  have hi := Surface.mem B.hd B.label (s.cont_op hξ.1)
  let v := hi.toLp _
  have he : ⇑v =ᵐ[μ B] op B.d a V f := hi.coeFn_toLp
  rw [← pair (B := B) he (v := B.J ζ) EventuallyEq.rfl]
  refine closure_minimal (s := {u : B.space | ∃ f, B.Reads u f}) ?_ (isClosed_eq (s.Q ξ).continuous
    (show Continuous (fun t => ⟪v,B.J t⟫) from continuous_const.inner B.J.continuous)) (B.dense ζ)
  rintro t ⟨g,hg⟩
  change s.Q ξ t = ⟪v,B.J t⟫
  rw [s.integral hξ hg,Surface.apply_op B.hd B.label hξ.1 hg.1 s.hV,
    pair (B := B) he (v := B.J t) hg.2.1]

lemma inj : Function.Injective s.K := by
  apply (injective_iff_map_eq_zero s.K).mpr
  intro ξ hξ
  have hz : B.J ξ = 0 := by
    have h : ∀ᵐ y ∂μ B, s.K ξ y = 0 :=
      (show ⇑(s.K ξ) =ᵐ[μ B] 0 from hξ.symm ▸ Lp.coeFn_zero ..)
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ..).symm
    filter_upwards [times_ae B s.root (u := B.J ξ) EventuallyEq.rfl,h,
      ae_restrict_mem B.measurable] with y hy hy' hD
    exact (mul_eq_zero.mp (hy.symm.trans hy')).resolve_left
      (Real.sqrt_pos.mpr (s.weight y hD)).ne'
  have hq : s.Q ξ = 0 := by
    apply ContinuousLinearMap.ext
    intro ζ
    refine closure_minimal ?_ (isClosed_eq (s.Q ξ).continuous (continuous_const (y := (0:ℝ)))) (B.dense ζ)
    rintro t ⟨g,hg⟩
    change s.Q ξ t = 0
    rw [s.symm,s.left hg,hz]
    have hi := Surface.mem B.hd B.label (s.cont_op hg.1)
    rw [← pair (B := B) (u := hi.toLp _) hi.coeFn_toLp
      (v := (0:B.L2)) EventuallyEq.rfl,inner_zero_right]
  obtain ⟨c,C,hC,h⟩ := s.coercive
  have ht := h ξ
  rw [s.plus,hq,hξ] at ht
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  exact (not_lt.mpr ht) (by simpa using mul_pos (mul_pos hC hp) hp)
end DataSet

end Corner.SurfaceSpec
