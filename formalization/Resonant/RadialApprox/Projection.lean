module
public import Resonant.RadialApprox.Quasi

@[expose] public noncomputable section
namespace Corner.RadialApprox
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k : ℕ} {v : Normal} {R : Family N} {a b c s r t h : ℝ}
  {i j : Bool} {f g u w : Line} {U V W : ℝ → Line} {K S : Set ℝ}
open Velocity
open ShellPolar ShellRadial RadialGround
open ShellInvariant ScaledLine
variable {D : Built v (0 : Field N) R} {χ η : Line} {L μ ν δ M : ℝ}
variable {C : ℝ} {V₀ : Line}
variable {κ : Line → ℝ} {d : ℝ} {l : ℕ}
open RadialGap

def rest (N : ℕ) (w f : Line) := w - dot N w f • f

lemma rest_prof (hf : Channel N h L V₀ μ f) (hw : Profile w) :
    Profile (rest N w f) :=
  profile_sub hw (hf.smul _).toProfile

lemma rest_orth (hf : UnitState N h L V₀ μ f) (hw : Profile w) :
    dot N f (rest N w f) = 0 := by
  rw [rest,dot_comm,dot_sub N hw.cont (hf.toChannel.smul _).cont hf.cont,dot_smul,
     show dot N f f = 1 from hf.unit,mul_one,sub_self]

lemma rest_mass (hf : UnitState N h L V₀ μ f) (hw : Profile w) :
    dot N (rest N w f) (rest N w f) = dot N w w - dot N w f ^ 2 := by
  rw [rest,square_minus N hw.cont hf.cont,show dot N f f = 1 from hf.unit]
  ring

lemma error_cont (hc : ContinuousOn V₀ band) (hw : Profile w) (N : ℕ) (h L a : ℝ) :
    ContinuousOn (error N h L V₀ w a) band :=
  (op_cont hc hw N h L).sub (show ContinuousOn (a • w) band from continuousOn_const.mul hw.cont)

lemma error_diag (hc : ContinuousOn V₀ band) (hw : Profile w) (N : ℕ) (h L a : ℝ) :
    dot N (error N h L V₀ w a) w = ShellRadial.energy N h L V₀ w - a * dot N w w := by
  rw [error,dot_sub N (op_cont hc hw _ _ _) (show ContinuousOn (a • w) band from continuousOn_const.mul hw.cont) hw.cont,dot_smul]
  rfl

lemma error_pair (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (hf : Channel N h L V₀ μ f) (hw : Profile w) (a : ℝ) :
    dot N (error N h L V₀ w a) f = (μ-a) * dot N w f := by
  have he : dot N (op N h L V₀ w) f = μ * dot N f w :=
    (radial_symmetric hN hh hc hw hf.toProfile L).trans (hf.pair w)
  rw [error,dot_sub N (op_cont hc hw _ _ _) (show ContinuousOn (a • w) band from continuousOn_const.mul hw.cont) hf.cont,dot_smul,
    he,dot_comm N f,sub_mul]

lemma error_rest (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (hf : Channel N h L V₀ μ f) (hw : Profile w) (a : ℝ) :
    dot N (error N h L V₀ w a) w =
      dot N (error N h L V₀ w a) (rest N w f) + (μ-a)*dot N w f ^ 2 := by
  rw [rest,dot_sub_right N hw.cont (hf.smul _).cont (error_cont hc hw _ _ _ _),
    dot_smul_right,error_pair hN hh hc hf hw]
  ring

lemma error_project (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (hf : UnitState N h L V₀ μ f) (hw : Profile w) (a : ℝ) :
    dot N (error N h L V₀ w a) (rest N w f) =
      ShellRadial.energy N h L V₀ (rest N w f) - a * dot N (rest N w f) (rest N w f) := by
  let u := rest N w f
  have hu := rest_prof hf.toChannel hw
  have he : dot N (op N h L V₀ u) f = μ * dot N f u :=
    (radial_symmetric hN hh hc hu hf.toProfile L).trans (hf.pair u)
  have h₁ : dot N (op N h L V₀ w) u = dot N (op N h L V₀ u) w :=
    radial_symmetric hN hh hc hw hu L
  have h₂ : dot N w u = dot N u u := by
    change dot N w (rest N w f) = dot N (w-dot N w f • f) (rest N w f)
    rw [dot_sub N hw.cont (hf.toChannel.smul _).cont hu.cont,dot_smul,rest_orth hf hw,
      mul_zero,sub_zero]
  have h₃ : ShellRadial.energy N h L V₀ u = dot N (op N h L V₀ u) w := by
    change dot N (op N h L V₀ u) (w-dot N w f • f) = _
    rw [dot_sub_right N hw.cont (hf.toChannel.smul _).cont (op_cont hc hu N h L),
      dot_smul_right,he,rest_orth hf hw,mul_zero,mul_zero,sub_zero]
  rw [error,dot_sub N (op_cont hc hw N h L) (show ContinuousOn (a • w) band from continuousOn_const.mul hw.cont) hu.cont,
    dot_smul,h₁,h₂,h₃]

end Corner.RadialApprox
