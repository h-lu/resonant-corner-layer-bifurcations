module
public import Resonant.FormSpeed.Potential

@[expose] public noncomputable section
namespace Corner.FormSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip
variable {p : Plane} {i₀ j₀ : Axis}

open Rayleigh Doublet
open scoped BoundedContinuousFunction
variable {F G : ℝ → Strip.Field} {g f : Wave} {Y Y₁ Y₂ : H} {d z x : ℝ}
  {p₁ : Ripple.Window v M} {X₀ : ℂ × ℂ}
open Band Shear Asymptotics
variable {q : Band.Point} {W : Strip.Field} {u₀ : Point → ℝ}
  {d₁ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}


def row (M : Cylinder) (h : ℝ) (p : Plane) : Row :=
  ![-(h*rateX M h p),-(h*Strip.drift M p),1]

def raw (v : Normal) (M : Cylinder) (i j : Axis) (h : ℝ) (p : Plane) :=
  dZ M h p i * dZ M h p j - Strip.normal i * Strip.normal j +
  (slide (Band.xx M) h p * row M h p i * row M h p j - M.ρ^2*tangent i*tangent j) +
  difference v M h p * val i * val j

lemma raw_eq (H : Strip.Frame M) (ht : M.toroidal = false) (v : Normal) (i j : Axis) (q : Point) :
    raw v M i j q.h q.p = change v M q i j := by
  rw [raw,change,zz_eq H ht]
  simp only [outer,slide,Band.loc,row,Band.nx,difference,Band.main]
  ring

lemma row_tame (H : Strip.Frame M) (i : Axis) : Tame (fun h p => row M h p i) := by
  fin_cases i
  · exact (Tame.time.mul (tame_x H)).neg
  · exact (Tame.time.mul (tame_drift H)).neg
  exact Tame.const 1

lemma normal_tame (H : Strip.Frame M) (i : Axis) : Tame (fun h p => dZ M h p i) := by
  fin_cases i
  · exact (tame_z H).neg
  · exact Tame.const 1
  exact Tame.const 0

lemma raw_tame (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : PlaneModel v d₁ D M) (i j : Axis) : Tame (raw v M i j) := by
  have H := frame hm.1
  have hn := ((normal_tame H i).mul (normal_tame H j)).sub
    (Tame.const (Strip.normal i * Strip.normal j))
  have ha := (((slide_tame (xx_smooth H)).mul (row_tame H i)).mul (row_tame H j)).sub
    (Tame.const (M.ρ^2*tangent i*tangent j))
  have hv' := ((difference_tame hv hd hD hm).mul (Tame.const (val i))).mul (Tame.const (val j))
  exact (hn.add ha).add hv'

lemma small_raw (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : PlaneModel v d₁ D M) (i j : Axis) :
    ∃ e, Shear.Poly e ∧ ∀ᶠ q in Band.limit, raw v M i j q.h q.p = q.h * e q := by
  obtain ⟨hw,e,he,h⟩ := matrix_lin hv hd hD hm i j
  refine ⟨_,hw.add (Shear.Poly.time.mul he),?_⟩
  filter_upwards [h] with q hq
  rw [raw_eq (frame hm.1) hm.2.1,hq]
  ring

lemma restore (hm : ModelSmooth M) (ht : M.toroidal = false) (hs : S.L.potential = v.lower)
    (hd : Valid M h) (i j : Axis) (p : Plane) :
    Strip.correction S M h i j p = switch M h p.1 * raw v M i j h p *
      FlatForm.wt h i * FlatForm.wt h j := by
  by_cases hp : InBand h p
  · rw [Band.restore hs M ⟨h,p,hp⟩ i j,← raw_eq (frame hm) ht]
  rw [Strip.correction,mask,hd.off (le_of_not_ge hp)]
  simp


end Corner.FormSpeed
