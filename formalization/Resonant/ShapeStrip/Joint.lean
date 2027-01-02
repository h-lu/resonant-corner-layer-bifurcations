module
public import Resonant.ShapeStrip.Regular

@[expose] public noncomputable section
namespace Corner.ShapeStrip
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
variable {B : Block v P}

abbrev Joint (F : Plane → Strip.Field) (ρ h : ℝ) (p : Plane) :=
  ContDiffAt ℝ ∞ (Function.uncurry F) ((ρ,h),p)

lemma slice {F : Plane → Strip.Field} (hf : Joint F ρ h p) (r : Plane) :
    Joint (fun w p => fderiv ℝ (F w) p r) ρ h p := by
  have hh : ContDiffAt ℝ ∞ (Function.uncurry fun w : Plane × Plane => F w.1)
      (((ρ,h),p),p) :=
    hf.comp (f := fun w : (Plane × Plane) × Plane => (w.1.1,w.2)) (((ρ,h),p),p)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hh.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

lemma smooth_x {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F : ℝ → ℝ → Z}
    (hf : SmoothPeriodic P.I F) (hr : ρ ∈ P.I) (h : ℝ) (p : Plane) :
    ContDiffAt ℝ ∞ (fun q : Plane × Plane => F q.1.1 q.2.2) ((ρ,h),p) :=
  ((hf ρ hr).2 p.2).comp (f := fun q : Plane × Plane => (q.1.1,q.2.2)) ((ρ,h),p)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd.snd)

namespace Block.Regular
variable (D : B.Regular ρ h)
include D

lemma a_reg (p : Plane) : Joint (fun w p => (B.Y w.1).a p.2) ρ h p :=
  smooth_x (ShapeAngle.radius_smooth B.family) D.shape h p

lemma da (p : Plane) : Joint (fun w p => deriv (B.Y w.1).a p.2) ρ h p :=
  smooth_x (ShapeAngle.derivative B.family.1 (ShapeAngle.radius_smooth B.family)) D.shape h p

lemma r_reg (p : Plane) : Joint (fun w => radius (B.Y w.1) w.2) ρ h p :=
  (contDiffAt_fst.snd.mul (D.a_reg p)).mul contDiffAt_snd.fst

lemma b_reg (p : Plane) : Joint (fun w => valB (B.Y w.1) w.2) ρ h p := by
  have hn := smooth_x (ShapeAngle.pulled B.family B.family.2.2.2.2.1) D.shape h p
  exact (D.a_reg p).add ((D.r_reg p).mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contDiffAt.comp _ hn))

lemma c_reg (hp : InBand h p) : Joint (fun w => valC (B.Y w.1) w.2) ρ h p := by
  have hg := smooth_x (ShapeAngle.derivative B.family.1
    (ShapeAngle.pulled B.family B.family.2.2.2.1)) D.shape h p
  have hn := smooth_x (ShapeAngle.derivative B.family.1
    (ShapeAngle.pulled B.family B.family.2.2.2.2.1)) D.shape h p
  have hz : deriv (B.Y ρ).γ p.2 + radius (B.Y ρ) h p • deriv (B.Y ρ).n p.2 ≠ 0 := by
    intro he
    have := D.cpos p hp
    simp only [valC,Cylinder.c,he,norm_zero,zero_div,lt_self_iff_false] at this
  exact ((hg.add ((D.r_reg p).smul hn)).norm ℝ hz).div
    (hg.norm ℝ (norm_pos_iff.mp (D.nz _))) (D.nz _).ne'

lemma log_reg (hp : InBand h p) : Joint (fun w => logVal (B.Y w.1) w.2) ρ h p := by
  have h₁ := D.pos p.2
  have h₂ := D.cpos p hp
  have h₃ := D.bpos p hp
  have h₄ : 0 < ρ := D.rho
  have hi : 0 < (B.Y ρ).a p.2 ^ 2 * valC (B.Y ρ) h p / (ρ * valB (B.Y ρ) h p ^ 1) := by
    positivity
  exact ((((D.a_reg p).pow 2).mul (D.c_reg hp)).div
    (contDiffAt_fst.fst.mul ((D.b_reg p).pow 1)) (mul_pos h₄ (pow_pos h₃ _)).ne').sqrt hi.ne'
    |>.log (D.valU_pos hp).ne'

end Block.Regular

end Corner.ShapeStrip
