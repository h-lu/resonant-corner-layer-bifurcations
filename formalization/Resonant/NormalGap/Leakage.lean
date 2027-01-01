module
public import Resonant.NormalGap.Schwarz
public import Resonant.Velocity.Cutoff

@[expose] public noncomputable section
namespace Corner.NormalGap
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
def taper (χ : Line) (ρ h : ℝ) (r : ℝ) := χ (ρ*(r/h))

lemma bare_cont (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface) (h : ℝ) :
    Continuous (bare v d h y) := by
  rw [bare_eq hd hy h]
  unfold Corner.Dilation.scale
  exact continuous_const.mul (hv.smooth.continuous.comp (continuous_const.mul continuous_id))

lemma scaled_sq (hd : Geometry d) (hy : y ∈ d.surface) (hh : 0 < h) (v : Normal) (t : ℝ) :
    width d h y * bare v d h y (width d h y*t)^2 = v.φ t ^ 2 := by
  have he := square_scaled hd hy hh (fun _ => 1) v t
  simpa only [shape_eq,one_mul,one_pow] using he

lemma diff_bound (hc : Cutoff χ d.r₀ a) (hh : 0 < h) (hr : h ≤ ρ) (r : ℝ) :
    |taper χ ρ h r - χ r| ≤ 2 * (a⁻¹ * (ρ * |r/h|)) := by
  have hp : 0 < ρ := hh.trans_le hr
  have ha := hc.pos
  by_cases he : ρ * |r/h| ≤ a
  · have h₁ : |r| ≤ a := by
      have hv := (mul_le_mul_of_nonneg_right hr (abs_nonneg (r/h))).trans he
      rwa [abs_div,abs_of_pos hh,mul_div_cancel₀ _ hh.ne'] at hv
    rw [taper,hc.on _ (by rwa [abs_mul,abs_of_pos hp]),hc.on _ h₁,sub_self,abs_zero]
    positivity
  have h₁ := (one_le_inv_mul₀ ha).mpr (le_of_not_ge he)
  have h₂ := (abs_sub ..).trans (add_le_add (hc.bound (ρ*(r/h))) (hc.bound r))
  unfold taper
  linarith only [h₁,h₂]

lemma taper_scaled (hd : Geometry d) (hy : y ∈ d.surface) (hb : Scales d B)
    (hc : Cutoff χ d.r₀ a) (hh : 0 < h) (hr : h ≤ ρ) (t : ℝ) :
    |taper χ ρ h (width d h y*t) - χ (width d h y*t)| ≤ ρ * (2 * loss a B t) := by
  refine (diff_bound hc hh hr _).trans ?_
  rw [width_mul,mul_div_cancel_left₀ _ hh.ne',loss]
  have ha := hc.pos
  have hp := hh.trans_le hr
  calc
    _ ≤ 2 * (a⁻¹ * (ρ * (B * |t|))) := by
      gcongr
      exact hb.arg hd hy t
    _ = _ := by ring

def leakage (v : Normal) (a B : ℝ) :=
  Major.cost v (fun t => (2 * loss a B t)^2)

lemma leakage_nonneg (v : Normal) (ha : 0 < a) (hb : 0 < B) : 0 ≤ leakage v a B :=
  ((((Major.const (show (0:ℝ) ≤ 2 by norm_num)).mul (loss_major ha hb)).pow 2).nonneg v)

lemma leak (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface) (hb : Scales d B)
    (hc : Cutoff χ d.r₀ a) (hh : 0 < h) (hr : h ≤ ρ) :
    (∫ r in window d, ((taper χ ρ h r - χ r)*bare v d h y r)^2) ≤ ρ^2 * leakage v a B := by
  have he (r) (h : r ∉ window d) : χ r = 0 :=
    RefBuild.cut_off hc.cut (le_of_not_ge fun ht => h (abs_le.mp ht))
  have ho (r) (h' : r ∉ window d) : taper χ ρ h r = 0 := by
    apply RefBuild.cut_off hc.cut
    rw [abs_mul,abs_of_pos (hh.trans_le hr),abs_div,abs_of_pos hh]
    have hl := le_of_not_ge (fun ht : |r| ≤ d.r₀ => h' (abs_le.mp ht))
    exact hl.trans ((mul_div_cancel₀ |r| hh.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right hr (by positivity)))
  rw [rescale (width_pos hd hh hy) _ (fun r hs => by simp [ho r hs,he r hs])]
  have hp := ((Major.const (show (0:ℝ) ≤ 2 by norm_num)).mul (loss_major hc.pos hb.pos)).pow 2
  have hb' (t : ℝ) :
      |(taper χ ρ h (width d h y*t) - χ (width d h y*t))^2| ≤ ρ^2 * (2 * loss a B t)^2 := by
    rw [abs_pow,← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (taper_scaled hd hy hb hc hh hr t) 2
  refine le_trans ?_ ((le_abs_self _).trans (hp.estimate hv hb'))
  exact le_of_eq (integral_congr_ae (Eventually.of_forall fun t => by
    dsimp only
    rw [mul_pow,mul_left_comm,scaled_sq hd hy hh]))


end Corner.NormalGap
