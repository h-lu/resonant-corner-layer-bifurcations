module
public import Resonant.Velocity.Jets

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
def modifier (d : Data N) (U : Family N) (h : ℝ) (x : E N) :=
  drift d U h x - 2*Z d U h x

def centered (v : Normal) (d : Data N) (U : Family N) (h : ℝ) (y : E N) (r : ℝ) :=
  modifier d U h (d.atR y r) - 2*alpha v d y

lemma inner_eq (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (he : Expansion v d D U W) (hy : y ∈ D) (hu : Virial.Regular d U h)
    (hx : d.atR y (h*s) ∈ d.closed) :
    centered v d U h y (h*s) + Zoom.root d y ^ 2 * density v (Zoom.root d y*s) =
      drift d U h (d.atR y (h*s)) + (h*s)*fderiv ℝ (Z d U h) (d.atR y (h*s)) (d.normal y) -
        s*deriv (jetError d U W 0 h y) s - 2*jetError d U W 0 h y s := by
  rw [centered,modifier,alpha,← root_sq hd (hD.1 hy),density,
    jet_diff hv hd hD he hy hu hx,jet_lower hd hD he hy]
  ring

lemma inner (hv : Calibrated v) (hD : Label d D) (he : Expansion v d D U W)
    (hu : Virial.Control d U c C A h) (hj : Jets d U W M h) (hy : y ∈ D)
    (hs : |h*s| ≤ Real.sqrt h) :
    |centered v d U h y (h*s) + Zoom.root d y ^ 2 * density v (Zoom.root d y*s)| ≤
      h * ((A + (|s|+2)*M) * (1+s^2)) := by
  have hx : d.atR y (h*s) ∈ d.closed := subset_closure
    (inside hu.geom hD ⟨y,hy,h*s,abs_le.mp (hs.trans hu.tube),rfl⟩)
  have h₁ := hu.rad y (hD.1 hy) s hs hx
  have h₂ := hj.value y (hD.1 hy) s hs
  have h₃ := hj.slope y (hD.1 hy) s hs
  rw [inner_eq hv hu.geom hD he hy hu.reg hx]
  have hl := (abs_mul s _).trans_le (mul_le_mul_of_nonneg_left h₃ (abs_nonneg s))
  have hr := (abs_mul 2 _).trans_le (mul_le_mul_of_nonneg_left h₂ (abs_nonneg 2))
  refine (abs_sub ..).trans ((add_le_add
    ((abs_sub ..).trans (add_le_add h₁ hl)) hr).trans ?_)
  rw [abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact le_of_eq (by ring)

def core (B A M t : ℝ) := (A + (B*|t|+2)*M) * (1+(B*|t|)^2)

lemma core_major (hb : 0 < B) (ha : 0 < A) (hm : 0 < M) : Major (core B A M) := by
  have ht := (Major.const hb.le).mul Major.coord
  exact ((Major.const ha.le).add ((ht.add (Major.const (by norm_num))).mul
    (Major.const hm.le))).mul ((Major.const zero_le_one).add (ht.pow 2))

lemma core_bound (hv : Calibrated v) (hD : Label d D) (he : Expansion v d D U W)
    (hu : Virial.Control d U c C A h) (hj : Jets d U W M h) (hb : Scales d B) (hy : y ∈ D)
    (hs : |width d h y*t| ≤ Real.sqrt h) :
    |centered v d U h y (width d h y*t) + Zoom.root d y ^ 2 * density v t| ≤
      h * core B A M t := by
  rw [width_mul] at hs ⊢
  have h₁ := inner hv hD he hu hj hy hs
  have hr := root_pos hu.geom (hD.1 hy)
  have hz : Zoom.root d y * scaled d y t = t := mul_div_cancel₀ _ hr.ne'
  rw [hz] at h₁
  have hl := hb.arg hu.geom (hD.1 hy) t
  have ha := hu.inner
  have hm := hj.pos
  have hp := hb.pos
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hu.pos.le)
  rw [core]
  refine mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add hl le_rfl) hm.le))
    (add_le_add le_rfl ?_) (by positivity) (by positivity)
  simpa using pow_le_pow_left₀ (abs_nonneg _) hl 2


end Corner.Velocity
