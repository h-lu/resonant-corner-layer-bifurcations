module
public import Resonant.Velocity.Cancellation

@[expose] public noncomputable section
namespace Corner.Velocity
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N : ℕ} {d : Data N} {x y z : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {ψ f g u w : Field N} {χ η : Line} {v : Normal}
  {I : Set ℝ}
open Compression
variable {U : Family N} {W : Coeff N} {p q c C M A B L : ℝ} {F G : Line}
def width (d : Data N) (h : ℝ) (y : E N) := h / Zoom.root d y

lemma root_pos (hd : Geometry d) (hy : y ∈ d.surface) : 0 < Zoom.root d y :=
  (Zoom.root_laws (hd.positive _ hy)).1

lemma width_pos (hd : Geometry d) (hh : 0 < h) (hy : y ∈ d.surface) :
    0 < width d h y := div_pos hh (root_pos hd hy)

lemma root_sq (hd : Geometry d) (hy : y ∈ d.surface) :
    Zoom.root d y ^ 2 = d.κ y ^ (2 / 3 : ℝ) := (Zoom.root_laws (hd.positive _ hy)).2.1

lemma square_scaled (hd : Geometry d) (hy : y ∈ d.surface) (hh : 0 < h)
    (χ : Line) (v : Normal) (t : ℝ) :
    width d h y * shape v d χ h y (width d h y*t) ^ 2 =
      χ (width d h y*t)^2 * v.φ t ^ 2 := by
  have hp := hd.positive _ hy
  have hr := root_pos hd hy
  have he : Zoom.root d y * (width d h y * t / h) = t := by
    unfold width
    field_simp
  have hs : (d.κ y^(1/6:ℝ))^2 = Zoom.root d y := by
    rw [← Real.rpow_mul_natCast hp.le,Zoom.root]
    norm_num
  rw [shape,fiber,show d.κ y ^ (1/3:ℝ) = Zoom.root d y from rfl,he,
    div_pow,Real.sq_sqrt hh.le,mul_pow,mul_pow,hs,width]
  field_simp

lemma scaled_amount (hd : Geometry d) (hy : y ∈ d.surface) (hc : Cut χ d.r₀)
    (hh : 0 < h) :
    amount v d χ h y = ∫ t, χ (width d h y*t)^2 * v.φ t ^ 2 := by
  rw [amount,rescale (width_pos hd hh hy) _ (fun _ ht => by simp [shape_off hc ht])]
  simp only [square_scaled hd hy hh]

def average (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (y : E N) (F : Line) :=
  ∫ r in window d, jac d y r * atom v d χ h y r ^ 2 * F r

lemma average_eq (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (hh : 0 < h) (F : Line) :
    average v d χ h y F = (∫ t, χ (width d h y*t)^2 * F (width d h y*t) * v.φ t ^ 2) /
      amount v d χ h y := by
  obtain ⟨T⟩ := collar hd
  have ha := amount_pos hv hd hc hh hy
  have he : average v d χ h y F = (∫ t in window d, shape v d χ h y t ^ 2 * F t) /
      amount v d χ h y := by
    rw [average,← integral_div]
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    have hj := Tube.jac_pos hd T hy (short T hr)
    dsimp only [atom]
    rw [div_pow,mul_pow,Real.sq_sqrt hj.le,Real.sq_sqrt ha.le]
    field_simp
  rw [he,rescale (width_pos hd hh hy) _ (fun _ ht => by simp [shape_off hc ht])]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← mul_assoc,square_scaled hd hy hh]
  ring


end Corner.Velocity
