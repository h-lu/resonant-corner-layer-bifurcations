module
public import Resonant.RayForm.Scaling

@[expose] public noncomputable section
namespace Corner.RayForm
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
def modelLoss (v : Normal) (B C M t : ℝ) :=
  M*(1+(B*|t|)^2) + (B*|t|)^2 * (C*envelope B t + 2*B^2 * |v.lower t|)

lemma model_major (hv : Calibrated v) (hb : 0 < B) (hC : 0 < C) (hM : 0 < M) :
    Major (modelLoss v B C M) := by
  have hs := ((Major.const hb.le).mul Major.coord).pow 2
  have hu := Major.abs hv.lower.1.continuous hv.lower.growth
  exact ((Major.const hM.le).mul ((Major.const zero_le_one).add hs)).add
    (hs.mul (((Major.const hC.le).mul (envelope_major hb)).add
      ((Major.const (show 0 ≤ 2*B^2 by positivity)).mul hu)))

lemma model_eq (hd : Geometry d) (hl : Label d D) (hy : y ∈ D) (hh : 0 < h)
    (v : Normal) (t : ℝ) : W₀ v d D y (width d h y*t/h) = Zoom.root d y ^ 2 * v.lower t := by
  rw [Zoom.W_value hd hl (hl.1 hy),ite_eq_left hy,← root_sq hd (hl.1 hy),
    width_mul,mul_div_cancel_left₀ _ hh.ne']
  change _ * v.lower (Zoom.root d y * scaled d y t) = _
  rw [scaled,mul_div_cancel₀ _ (root_pos hd (hl.1 hy)).ne']

lemma near_model (he : Expansion v d D U W) (hj : Velocity.Jets d U W M h) (hb : Scales d B)
    (hd : Geometry d) (hy : y ∈ d.surface) (hh : 0 < h) (hs : |width d h y*t| ≤ Real.sqrt h) :
    |Z d U h (d.atR y (width d h y*t)) - 2*W₀ v d D y (width d h y*t/h)| ≤
      h * (M*(1+(B*|t|)^2)) := by
  rw [width_mul] at hs ⊢
  rw [mul_div_cancel_left₀ _ hh.ne',← jet_eq he hy]
  have hi := pow_le_pow_left₀ (abs_nonneg _) (hb.arg hd hy t) 2
  rw [sq_abs] at hi
  refine (hj.value _ hy _ hs).trans ?_
  rw [mul_comm M, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl hi)
    hj.pos.le) hh.le

lemma far_model (hu : Virial.Control d U c C A h) (hb : Scales d B) (hl : Label d D)
    (hy : y ∈ D) (hr : width d h y*t ∈ window d)
    (hs : Real.sqrt h < |width d h y*t|) :
    |Z d U h (d.atR y (width d h y*t)) - 2*W₀ v d D y (width d h y*t/h)| ≤
      h * ((B*|t|)^2 * (C*envelope B t + 2*B^2 * |v.lower t|)) := by
  have hw := hb.weighted hu.geom (hl.1 hy) hu.pos hr
  have hz := hu.high _ (ray_mem hu.geom (hl.1 hy) hr)
  have hz' := ((le_add_of_nonneg_right (abs_nonneg _)).trans hz).trans
    (mul_le_mul_of_nonneg_left hw hu.large.le)
  rw [model_eq hu.geom hl hy hu.pos,← mul_assoc h]
  have hq : 0 ≤ C*envelope B t + 2*B^2 * |v.lower t| := add_nonneg
    (mul_nonneg hu.large.le ((envelope_major hb.pos).pos t)) (by positivity)
  refine (abs_sub ..).trans ((add_le_add hz' ?_).trans
    (le_mul_of_one_le_left hq (tail_factor hu.geom hb (hl.1 hy) hu.pos hs)))
  simp only [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),
    abs_of_nonneg (sq_nonneg (Zoom.root d y)),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (root_bound hu.geom hb (hl.1 hy)) (by norm_num)) (abs_nonneg _)



def mismatch (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N) (h : ℝ) (y : E N)
    (r : ℝ) := (Z d U h (d.atR y r) - 2*W₀ v d D y (r/h))/h

lemma error_le (hl : Label d D) (he : Expansion v d D U W)
    (hu : Virial.Control d U c C A h) (hj : Velocity.Jets d U W M h) (hb : Scales d B)
    (hy : y ∈ D) (hr : r ∈ window d) :
    |mismatch v d D U h y r| ≤ modelLoss v B C M (Zoom.root d y/h*r) := by
  let t := Zoom.root d y/h*r
  have hm : width d h y*t = r := by
    have hp := hu.pos
    have hq := root_pos hu.geom (hl.1 hy)
    unfold width t
    field_simp
  have hp := hu.pos
  let X := M*(1+(B*|t|)^2)
  let Y := (B*|t|)^2 * (C*envelope B t + 2*B^2 * |v.lower t|)
  have hx : 0 ≤ X := mul_nonneg hj.pos.le (by positivity)
  have hy' : 0 ≤ Y := mul_nonneg (sq_nonneg _) (add_nonneg
    (mul_nonneg hu.large.le ((envelope_major hb.pos).pos t)) (by positivity))
  change |mismatch v d D U h y r| ≤ X+Y
  rw [mismatch,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm (X+Y),← hm]
  rcases le_or_gt |width d h y*t| (Real.sqrt h) with hs|hs
  · exact (near_model he hj hb hu.geom (hl.1 hy) hp hs).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy') hp.le)
  exact (far_model hu hb hl hy (hm ▸ hr) hs).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) hp.le)

lemma potential_bound (hv : Calibrated v) (hl : Label d D) (he : Expansion v d D U W)
    (hu : Virial.Control d U c C A h) (hj : Velocity.Jets d U W M h) (hb : Scales d B)
    (hy : y ∈ D) (hc : Cutoff χ d.r₀ a) :
    Sized d (fun r => mismatch v d D U h y r * shape v d χ h y r)
      (total (fun t => modelLoss v B C M t * v.φ t)) := by
  have hs := hl.1 hy
  have hP := model_major hv hb.pos hu.large hj.pos
  have h₁ := weighted_base hv hu.geom hs hu.pos hP
  have h₂ : ContinuousOn (mismatch v d D U h y) (window d) :=
    ((radial_cont hu.geom hs hu.potential).sub
      (continuousOn_const.mul (W_cont hv hu.geom hl hs h).continuousOn)).div_const h
  refine h₁.dom (h₂.mul (shape_cont hv hc.cut).continuousOn) ?_
  intro r hr
  simp only [shape_eq,abs_mul,abs_of_nonneg (hP.pos _)]
  exact mul_le_mul (error_le hl he hu hj hb hy hr)
    (mul_le_of_le_one_left (abs_nonneg _) (hc.bound r)) (by positivity) (hP.pos _)


end Corner.RayForm
