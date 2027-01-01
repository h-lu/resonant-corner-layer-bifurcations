module
public import Resonant.Velocity.Inner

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
open Virial Counting
variable {l : ℝ}
lemma modifier_bound (hu : Virial.Control d U c C A h) (hx : x ∈ d.closed) :
    |modifier d U h x| ≤ 2*C * weight d h x := by
  have he := hu.high _ hx
  rw [modifier]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [he,abs_nonneg (drift d U h x)]

def unscaled (v : Normal) (B C t : ℝ) :=
  2*C * envelope B t + 2*|v.a| * B^2 + B^2 * |density v t|

lemma unscaled_major (hv : Calibrated v) (hb : 0 < B) (hC : 0 < C) :
    Major (unscaled v B C) :=
  (((Major.const (a := 2*C) (by positivity)).mul (envelope_major hb)).add
    (Major.const (a := 2*|v.a| * B^2) (by positivity))).add
      ((Major.const (sq_nonneg B)).mul (Major.density_abs hv))

lemma root_bound (hd : Geometry d) (hb : Scales d B) (hy : y ∈ d.surface) :
    Zoom.root d y ^ 2 ≤ B ^ 2 :=
  pow_le_pow_left₀ (root_pos hd hy).le (hb.upper y hy) 2

lemma norm_centered (v : Normal) (hu : Virial.Control d U c C A h)
    (hb : Scales d B) (hy : y ∈ d.surface) (ht : width d h y*t ∈ window d) :
    |centered v d U h y (width d h y*t) + Zoom.root d y ^ 2 * density v t| ≤
      unscaled v B C t := by
  obtain ⟨T⟩ := collar hu.geom
  have hx := (T.local_info _ (RefBuild.atR_mem hu.geom hy (short T ht))).1
  have hm := (modifier_bound hu (subset_closure hx)).trans
    (mul_le_mul_of_nonneg_left (hb.weighted hu.geom hy hu.pos ht)
      (mul_nonneg (by norm_num) hu.large.le))
  have hr := root_bound hu.geom hb hy
  rw [centered,alpha,← root_sq hu.geom hy,unscaled]
  refine (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add hm ?_)) ?_)
  · simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg
      (sq_nonneg (Zoom.root d y)),← mul_assoc]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  rw [abs_mul,abs_of_nonneg (sq_nonneg (Zoom.root d y))]
  exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)

lemma tail_factor (hd : Geometry d) (hb : Scales d B) (hy : y ∈ d.surface)
    (hh : 0 < h) (hs : Real.sqrt h < |width d h y*t|) : 1 ≤ h*(B*|t|)^2 := by
  rw [width_mul,abs_mul,abs_of_pos hh] at hs
  have hl := hs.le.trans (mul_le_mul_of_nonneg_left (hb.arg hd hy t) hh.le)
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2
  rw [Real.sq_sqrt hh.le,mul_pow,sq,mul_assoc] at he
  exact (mul_le_mul_iff_right₀ hh).mp (by simpa only [mul_one] using he)

def outside (v : Normal) (B C t : ℝ) := (B*|t|)^2 * unscaled v B C t

lemma outside_major (hv : Calibrated v) (hb : 0 < B) (hC : 0 < C) :
    Major (outside v B C) :=
  (((Major.const hb.le).mul Major.coord).pow 2).mul (unscaled_major hv hb hC)

lemma outer_bound (hv : Calibrated v) (hu : Virial.Control d U c C A h)
    (hb : Scales d B) (hy : y ∈ d.surface) (ht : width d h y*t ∈ window d)
    (hs : Real.sqrt h < |width d h y*t|) :
    |centered v d U h y (width d h y*t) + Zoom.root d y ^ 2 * density v t| ≤
      h * outside v B C t := by
  rw [outside,← mul_assoc]
  exact (norm_centered v hu hb hy ht).trans (le_mul_of_one_le_left
    ((unscaled_major hv hb.pos hu.large).pos _) (tail_factor hu.geom hb hy hu.pos hs))


end Corner.Velocity
