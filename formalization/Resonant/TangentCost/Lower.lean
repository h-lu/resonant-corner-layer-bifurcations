module
public import Resonant.TangentCost.Balance

@[expose] public noncomputable section
namespace Corner.TangentCost
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
open Physical Outside Compression Velocity NormalGap RayForm
open SliceForm (tang tang_inner field size dot physical flat left right)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {u ψ p q : Field N} {U : Family N} {X Y : ℝ → E N} {χ η f g F G : Line}
  {v : Normal} {W : Coeff N} {r s t a b c h C B K M A L ε δ l R : ℝ} {i j m : ℕ}
open RayMoment (Row tilt)
open SliceForm (val field_cont left_cont right_cont delta_bound reverse_bound)
variable (H : Row v T χ K h y)

def low (K δ : ℝ) := 2*K + K^3 + K/δ

include H
lemma error (hl : Label d D) (hy : y ∈ D) (hu : ClassicalField d u) (hδ : 0 < δ)
    (e : E N) :
    -(δ * mass d y (trace d y (rest T D v χ h u)) + (K/δ)*h^2*‖e‖^2) ≤
      2 * mixed v d χ h y e (field d h y (rest T D v χ h u)) := by
  let ψ := rest T D v χ h u
  have hψ : ClassicalField d ψ := rest_reg H.cal H.geom T hl H.cut H.small hu
  have he := SliceForm.cross_zero H.cal H.geom T hl hy H.cut H.small hu e
  have hr := SliceForm.right_pair H.geom H.base hψ
    (right_cont H.cal H.geom H.base H.cut) H.rightB e
  have hp := H.metric.pos
  have ht := mul_le_mul_of_nonneg_left hr (sq_nonneg (2*(-h)))
  have hm : 0 ≤ mass d y (trace d y ψ) := mass_nonneg H.geom H.base _
  change -(δ * mass d y (trace d y ψ) + _) ≤ 2 * ∫ r in window d, _
  rw [he,← mul_assoc]
  have hh := RayForm.young (x := 2*(-h) * (∫ r in window d, val d y ψ r *
    ⟪e,right v d χ h y r⟫)) (p := 4*K*h^2*‖e‖^2) hδ (by positivity) hm (by linarith only [ht])
  convert hh using 2
  field_simp

lemma lower (hl : Label d D) (hy : y ∈ D) (hu : ClassicalField d u) (hδ : 0 < δ) :
    let f := amplitude v d χ h u
    let e := h • tang d y f
    ‖e‖^2 - low K δ*h^2*(‖e‖^2 + f y ^ 2) -
      δ * mass d y (trace d y (rest T D v χ h u)) ≤ size d (actual d h y u) := by
  intro f e
  have hp : Parts v d χ h y e u (f y) (field d h y (rest T D v χ h u)) :=
    fun _ hr => SliceForm.split H.cal H.geom T hl hy H.cut H.small hu hr
  have hs := rest_reg H.cal H.geom T hl H.cut H.small hu
  have hm := error H hl hy hu hδ e
  have ht := (abs_le.mp (tilt_error H (f y) e)).1
  have hq := mul_le_mul_of_nonneg_right H.close (sq_nonneg ‖e‖)
  have hb := bend_error H e
  have hk := H.metric.pos
  have he : 0 ≤ (K + K^3 + K / δ)*h^2*(f y)^2 := by positivity
  rw [balance H hu (field_cont H.geom H.base hs) hp]
  unfold low
  linarith only [hm,ht,hq,hb,he,SliceForm.size_nonneg d
    (actual d h y u - frame v d χ h y e)]

end Corner.TangentCost
