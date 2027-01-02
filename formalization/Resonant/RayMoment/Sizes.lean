module
public import Resonant.RayMoment.Even

@[expose] public noncomputable section
namespace Corner.RayMoment
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
open Physical Outside Compression Velocity NormalGap RayForm
open SliceForm (tang tang_inner field size dot physical flat left right)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {u ψ p q : Field N} {U : Family N} {X Y : ℝ → E N} {χ η f g F G : Line}
  {v : Normal} {W : Coeff N} {r s t a b c h C B K M A L ε δ l R : ℝ} {i j m : ℕ}

def weight (B t : ℝ) := B*|t|

lemma major (hb : 0 < B) : Major (weight B) := (Major.const hb.le).mul Major.coord

lemma width_bound (hd : Geometry d) (hb : Scales d B) (hy : y ∈ d.surface) (hh : 0 < h)
    (t : ℝ) : |width d h y*t| ≤ h * weight B t := by
  rw [width_mul,abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left (hb.arg hd hy t) hh.le

lemma moments (hv : Calibrated v) (hd : Geometry d) (hc : Cutoff χ d.r₀ a)
    (hb : Scales d B) (hy : y ∈ d.surface) (hh : 0 < h) (i : ℕ) :
    (∫ r in window d, |r|^i * shape v d χ h y r ^ 2) ≤
      h^i * Major.cost v (fun t => (weight B t)^i) := by
  rw [scaled hd hy hh hc.cut v (fun r => |r|^i)]
  refine (le_abs_self _).trans (((major hb.pos).pow i).estimate hv fun t => ?_)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity : 0 ≤ |width d h y*t|^i),
    ← mul_pow]
  exact (mul_le_of_le_one_left (by positivity) (hc.sq _)).trans
    (pow_le_pow_left₀ (abs_nonneg _) (width_bound hd hb hy hh t) _)

lemma deviation (hc : Cutoff χ d.r₀ a) (r : ℝ) :
    |1 - χ r^2| ≤ (a⁻¹ * |r|)^2 := by
  by_cases he : |r| ≤ a
  · simpa only [hc.on r he,one_pow,sub_self,abs_zero] using sq_nonneg (a⁻¹ * |r|)
  rw [abs_of_nonneg (sub_nonneg.mpr (hc.sq _))]
  exact (sub_le_self _ (sq_nonneg _)).trans
    (one_le_pow₀ ((one_le_inv_mul₀ hc.pos).mpr (le_of_not_ge he)))

lemma amount_small (hv : Calibrated v) (hd : Geometry d) (hc : Cutoff χ d.r₀ a)
    (hb : Scales d B) (hy : y ∈ d.surface) (hh : 0 < h) :
    |1 - amount v d χ h y| ≤ h^2 * Major.cost v (fun t => loss a B t ^ 2) := by
  have hh' (t) : |1 - χ (width d h y*t)^2| ≤ h^2 * loss a B t ^ 2 := by
    refine (deviation hc _).trans ?_
    rw [← mul_pow,loss,mul_left_comm h]
    exact pow_le_pow_left₀ (by have := hc.pos; positivity)
      (mul_le_mul_of_nonneg_left (width_bound hd hb hy hh t) (inv_pos.mpr hc.pos).le) 2
  have he := ((loss_major hc.pos hb.pos).pow 2).estimate hv hh'
  simp only [sub_mul,one_mul,integral_sub hv.mode.2.1 (cutoff_int hv hc _),
    hv.mode.2.2.1] at he
  rwa [scaled_amount hd hy hc.cut hh]

lemma amount_le (hv : Calibrated v) (hd : Geometry d) (hc : Cutoff χ d.r₀ a)
    (hy : y ∈ d.surface) (hh : 0 < h) : amount v d χ h y ≤ 1 :=
  (shape_bound hv hd hy hc hh).bound

end Corner.RayMoment
