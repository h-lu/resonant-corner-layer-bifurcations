module
public import Resonant.Ripple.Amplitude

@[expose] public noncomputable section
namespace Corner.Ripple
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}
open Carrier
variable {ι : Type} {F G₀ : ι → Wave} {d e : ι → ℂ} {l : ℝ → ℂ}
variable {q : Window v M} {U V : ℝ → Line} {m : ℕ}
open Envelope


def tiltedSlope (v : Normal) : ℝ → Line := fun _ z => z * deriv v.φ z

namespace Window

variable (q : Window v M)

def front : Axis → Wave := ![ground v,axial (deriv v.φ),(Complex.I*q.vel) • ground v]

def row0 : Wave := toWave (row v.φ * potential M) +
  (-1:ℂ) • shade (row (deriv v.φ)) (Shear.volumeZ M)

def row1 : Wave := (-1:ℂ) • shade (row v.φ) (Shear.volumeZ M) +
  (-(Complex.I * M.ρ^2) * q.vel) • shade (tilt v) (Shear.twist M)

def row2 : Wave := (-(M.ρ:ℂ)^2) • shade (tiltedSlope v) (Shear.twist M) +
  (Complex.I * q.vel) • shade (tilt v) (Shear.warp M)

def flow : Axis → Wave := ![row0 (v := v) (M := M),q.row1,q.row2]

lemma distribution (i : Axis) (z x : ℝ) :
    q.flow i z x = ∑ j, (Shear.leading M (z,x) i j:ℂ) * q.front j z x := by
  fin_cases i <;>
    simp [flow,front,Shear.leading,Fin.sum_univ_three,row0,row1,row2,ground,axial,
      row,toWave,shade,angular,tilt,tiltedSlope] <;> ring

end Window

lemma flow_finite (hv : Calibrated v) (hm : ModelSmooth M)
    (hf : Symbolic 2 (Envelope.first M)) (i : Axis) :
    FiniteWaves (fun q : Window v M => q.flow i) := by
  have h₀ := base hv
  have h₁ : Pulse (row (deriv v.φ)) := h₀.deriv
  have ht : Pulse (tilt v) := h₀.times
  have hs : Pulse (tiltedSlope v) := h₁.times
  have hz := Shear.volume_reg (frame hm)
  have hw := Shear.warp_reg (frame hm)
  have hg := Shear.twist_reg (frame hm)
  have hl := vel_limit hm (v := v)
  fin_cases i
  · exact (FiniteWaves.fixed (h₀.mul (pot hm hf)).rapid).add
      (.scale (Limited.const (-1)) (.fixed (shade_ok h₁ hz)))
  · exact (FiniteWaves.scale (Limited.const (-1)) (.fixed (shade_ok h₀ hz))).add
      (.scale ((Limited.const (-(Complex.I * M.ρ^2))).mul hl) (.fixed (shade_ok ht hg)))
  exact (FiniteWaves.scale (Limited.const (-(M.ρ:ℂ)^2)) (.fixed (shade_ok hs hg))).add
    (.scale ((Limited.const Complex.I).mul hl) (.fixed (shade_ok ht hw)))


end Corner.Ripple
