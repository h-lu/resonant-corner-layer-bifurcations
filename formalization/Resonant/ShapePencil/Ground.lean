module
public import Resonant.ShapePencil.Head

@[expose] public noncomputable section
namespace Corner.ShapePencil
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open ShapeODE (Profile Sector Growing Plane)
open ShapePulse (Light)
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p q : Plane}
  {F G U V : Profile} {X Y : ℝ → Line} {m₀ m₁ : ℤ}
  {A B D W T : Plane → Wave} {d e : Plane → ℂ} {α β : ℂ} {f g w u : Wave}
open ShapeAmp Ripple ShapeFlow
open Harmonics.Amplitude (color)
open Strip (Axis)
open Pencil (Clean)
variable {L Q : ShapeAmp.Action} {a₀ b₀ : Axis}
variable {Z : Entries} {r₀ : Line}

open NormalODE (rd)

lemma field_at (F : Profile) (p : Plane) (z x : ℝ) :
    field F p z x = (F (p.1,x) z:ℂ) := rfl

lemma field_dz (hf : Light I F) (hp : p ∈ Sector I) :
    dz (field F p) = field (rd F 1) p := by
  rw [field,field,dz_real (hf.toPulse.slice hp.1),ShapePulse.deriv_fiber]

lemma row_ground (hv : Calibrated v) (Z : Entries) (i : Axis) (p : Plane) :
    row Z i 0 p (Ripple.ground v) = field (part v Z i) p + vel p • field (side v Z i) p := by
  funext z x
  simp only [row,product,Finset.sum_apply,Fin.sum_univ_three,front,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
    slope_ground hv,field_at,parts,side,ShapePulse.ground]
  change (v.φ z:ℂ)*_ + ((deriv v.φ z:ℝ):ℂ)*_ + vel p * (v.φ z:ℂ) * _ = _
  push_cast
  ring

lemma Table.derivative (H : Table I Z) (hv : Calibrated v) (hp : p ∈ Sector I) :
    dz (row Z 1 0 p (Ripple.ground v)) =
      field (rd (part v Z 1) 1) p + vel p • field (rd (side v Z 1) 1) p := by
  have ha := H.part_ok hv 1
  have hb := H.side_ok hv 1
  have hg := (Amp.wave hb).rapid hp
  rw [row_ground hv,add_z ((Amp.wave ha).rapid hp) (smul_rapid hg _),smul_z hg,
    field_dz ha hp,field_dz hb hp]

def twist (v : Normal) (Z : Entries) : Profile :=
  side v Z 0 - rd (side v Z 1) 1 - part v Z 2

lemma Table.first (H : Table I Z) (hv : Calibrated v) (hp : p ∈ Sector I) :
    powers Z 0 p (Ripple.ground v) =
      field (direct v Z) p + vel p • field (twist v Z) p -
        (vel p)^2 • field (side v Z 2) p := by
  simp only [powers,Pi.add_apply,free,flat_ground,smul_zero,zero_add,main,divisor]
  rw [H.derivative hv hp,row_ground hv,row_ground hv]
  funext z x
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,field_at,direct,twist,
    Complex.ofReal_sub]
  ring

lemma Head.twist_eq (H : Head I Z X) (hv : Calibrated v) (hp : p ∈ Sector I) (z : ℝ) :
    twist v Z p z = -(v.φ z + 2*z*deriv v.φ z) * X p.1 p.2 := by
  have he : side v Z 1 p = fun t => v.φ t * (t * X p.1 p.2) := by
    funext t
    simp only [side,Pi.mul_apply,H.tilt _ hp,ShapePulse.ground]
  have hd := ((hv.smooth.differentiable (by simp) z).hasDerivAt.mul
    ((hasDerivAt_id' z).mul_const (X p.1 p.2))).deriv
  rw [Pi.mul_def] at hd
  simp only [twist,Pi.sub_apply,rd,iteratedDeriv_one,he,hd,parts,H.symm _ hp 2 0,
    H.symm _ hp 2 1,H.tilt _ hp]
  simp only [side,Pi.mul_apply,ShapePulse.ground]
  ring

end Corner.ShapePencil
