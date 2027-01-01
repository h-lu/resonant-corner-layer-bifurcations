module
public import Resonant.ShapePencil.Powers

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

lemma front_tint (hf : rapidWave f) (r : Line) (i : Axis) (p : Plane) :
    front i p (f * color r) = front i p f * color r := by
  fin_cases i
  · rfl
  · exact dz_tint hf _
  exact (smul_mul_assoc ..).symm

lemma row_tint (hf : rapidWave f) (Z : Entries) (r : Line) (i : Axis) (p : Plane) :
    row Z i 0 p (f * color r) = row Z i 0 p f * color r := by
  simp only [row,product,Finset.sum_apply,front_tint hf,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => mul_right_comm ..

lemma Table.main_tint (H : Table I Z) (hv : Calibrated v) (r : Line) (hp : p ∈ Sector I) :
    main Z 0 p (Ripple.ground v * color r) =
      main Z 0 p (Ripple.ground v) * color r := by
  have hh := ((H.row_ok 1 0).apply (Amp.base hv I)).rapid hp
  simp only [main,divisor,row_tint (ground_ok hv),sub_mul,smul_mul_assoc]
  rw [show dz (row Z 1 0 p (Ripple.ground v) * color r) =
    dz (row Z 1 0 p (Ripple.ground v)) * color r from dz_tint hh _]

lemma Table.shift (H : Table I Z) (hv : Calibrated v) (hp : p ∈ Sector I)
    (hr : Envelope.Smooth r₀) :
    powers Z 0 p (Ripple.ground v * color r₀) =
      powers Z 0 p (Ripple.ground v) * color r₀ -
        link p • mom p • (Ripple.ground v * color (deriv r₀)) := by
  simp only [powers,free,Pi.add_apply,H.main_tint hv _ hp,Pencil.dx_tint (ground_ok hv) hr,
    flat_ground,zero_mul,zero_add,neg_smul,smul_zero,neg_zero,velocity,smul_smul]
  abel

end Corner.ShapePencil
