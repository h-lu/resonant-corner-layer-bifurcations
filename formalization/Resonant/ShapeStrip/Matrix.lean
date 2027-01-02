module
public import Resonant.ShapeStrip.Joint

@[expose] public noncomputable section
namespace Corner.ShapeStrip
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
variable {B : Block v P}

namespace Block.Regular
variable (D : B.Regular ρ h)
include D

lemma drift_reg (p : Plane) : Joint (fun w => drift (B.Y w.1)) ρ h p :=
  (contDiffAt_snd.fst.mul (D.da p)).div (D.a_reg p) (D.pos _).ne'

lemma dz_reg (hp : InBand h p) : Joint (fun w => rateZ (B.Y w.1) w.2) ρ h p :=
  slice (D.log_reg hp) _

lemma dx_reg (hp : InBand h p) : Joint (fun w => rateX (B.Y w.1) w.2) ρ h p :=
  (slice (D.log_reg hp) _).sub ((D.drift_reg p).mul (D.dz_reg hp))

lemma rowZ (hp : InBand h p) (i : Axis) : Joint (fun w p => dZ (B.Y w.1) w.2 p i) ρ h p := by
  fin_cases i
  · exact (D.dz_reg hp).neg
  · exact contDiffAt_const
  · exact contDiffAt_const

lemma rowX (hp : InBand h p) (i : Axis) : Joint (fun w p => dX (B.Y w.1) w.2 p i) ρ h p := by
  fin_cases i
  · exact (D.dx_reg hp).neg
  · exact (D.drift_reg p).neg
  · exact contDiffAt_const

lemma fz (p : Plane) : Joint (fun w => fZ (B.Y w.1) w.2) ρ h p :=
  ((D.b_reg p).div (D.a_reg p) (D.pos _).ne').pow 2

lemma fx (hp : InBand h p) : Joint (fun w => fX (B.Y w.1) w.2) ρ h p :=
  (((contDiffAt_fst.snd.mul contDiffAt_fst.fst).mul (D.b_reg p)).div
    ((D.a_reg p).mul (D.c_reg hp)) (mul_pos (D.pos _) (D.cpos _ hp)).ne').pow 2

lemma pot_reg (p : Plane) : Joint (fun w => pot (B.Y w.1) w.2) ρ h p :=
  (ShapeSum.joint_raw B.choice.toChosen B.profiles B.family D.shape D.hp p.1 p.2).comp
    (f := fun q : Plane × Plane => (q.1.1,q.1.2,q.2)) ((ρ,h),p)
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))

lemma fv (p : Plane) : Joint (fun w => fV (B.Y w.1) w.2) ρ h p :=
  ((D.b_reg p).pow 2).mul (D.pot_reg p)

lemma curved_reg (hp : InBand h p) (i j : Axis) :
    Joint (fun w p => Strip.curved (B.Y w.1) w.2 p i j) ρ h p :=
  ((((D.fz p).mul (D.rowZ hp i)).mul (D.rowZ hp j)).add
    (((D.fx hp).mul (D.rowX hp i)).mul (D.rowX hp j))).add
    (((D.fv p).mul contDiffAt_const).mul contDiffAt_const)

omit D in
lemma flat_reg (B : Block v P) (S : Scale) (ρ h : ℝ) (p : Plane) (i j : Axis) :
    Joint (fun w p => Strip.flat S (B.Y w.1) w.2 p i j) ρ h p :=
  (contDiffAt_const.add ((((contDiffAt_fst.snd.mul contDiffAt_fst.fst).pow 2).mul
    contDiffAt_const).mul contDiffAt_const)).add
    (((contDiffAt_const.mul (S.L.valid.smooth.comp contDiff_snd.fst).contDiffAt).mul
      contDiffAt_const).mul contDiffAt_const)

end Block.Regular

end Corner.ShapeStrip
