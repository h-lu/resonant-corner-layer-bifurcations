module
public import Resonant.PulsePrep.Mass

@[expose] public noncomputable section
namespace Corner.PulsePrep
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside Annulus FiniteMean Passage Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η χ₁ χ₂ G F : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ} {Y : Set (Field N)}
  {p : Pulses N} {A₀ W : Past N} {T : Collar d} {B K M R δ : ℝ} {i k n j : ℕ}

def Mean (v : Normal) (F : Line) (b : ℝ) :=
  Continuous F ∧ (∫ t, F t * v.φ t ^ 2) = b

lemma Mean.centered (hv : Calibrated v) (hm : Mean v F b)
    (hb : ∀ t, |F t| ≤ C) :
    Integrable (fun t => (F t-b) * v.φ t ^ 2) ∧ (∫ t, (F t-b) * v.φ t ^ 2) = 0 := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  have hi : Integrable (fun t => F t * v.φ t ^ 2) := by
    refine (hv.mode.2.1.const_mul C).mono'
      (hm.1.mul (hv.smooth.continuous.pow 2)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (v.φ t))]
    exact mul_le_mul_of_nonneg_right (hb _) (sq_nonneg _)
  simp only [sub_mul]
  refine ⟨hi.sub (hv.mode.2.1.const_mul b),?_⟩
  rw [integral_sub hi (hv.mode.2.1.const_mul _),integral_const_mul,hm.2,hv.mode.2.2.1]
  ring

lemma avg (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface) (hc : Cutoff χ d.r₀ a)
    (hh : 0 < h) (ha : 1/2 ≤ amount v d χ h y)
    (hf : ContinuousOn f d.closed) (hg : Major G)
    (hi : Integrable (fun t => F t * v.φ t^2)) (hz : (∫ t, F t * v.φ t^2) = 0)
    (he : ∀ t, |χ (width d h y*t)^2 * f (d.atR y (width d h y*t)) - F t| ≤ h * G t) :
    |average v d χ h y (fun r => f (d.atR y r))| ≤ 2*Major.cost v G*h := by
  have hp := amount_pos hv hd hc.cut hh hy
  rw [average_eq hv hd hy hc.cut hh,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hj := integrable_scaled hv hc (radial_cont hd hy hf) (width d h y)
  have ht := hg.estimate hv he
  simp only [sub_mul,integral_sub hj hi,hz,sub_zero] at ht
  refine ht.trans ?_
  linarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg (hg.nonneg v) hh.le)]

def Matches (d : Data N) (D : Set (E N)) (F : Line) (ρ C h : ℝ) (f : Field N) :=
  ContinuousOn f d.closed ∧ SupLE d f C ∧
    ∀ y ∈ D, ∀ t, |width d h y*t| ≤ ρ → |f (d.atR y (width d h y*t)) - F t| ≤ h*C

def bound (B C a ρ t : ℝ) := C + C * loss a B t + 2*C * loss ρ B t

lemma bound_major (hb : 0 < B) (hc : 0 ≤ C) (ha : 0 < a) (hr : 0 < ρ) :
    Major (bound B C a ρ) :=
  ((Major.const hc).add ((Major.const hc).mul (loss_major ha hb))).add
    ((Major.const (by positivity : 0 ≤ 2*C)).mul (loss_major hr hb))



lemma Matches.control (hs : Matches d D F ρ C h f) (hd : Geometry d)
    (hl : Label d D) (hy : y ∈ D) (hc : Cutoff χ d.r₀ a) (hh : 0 < h)
    (hρ : ρ ∈ Ioo 0 d.r₀) (hb : Scales d B) (hF : ∀ t, |F t| ≤ C) (t : ℝ) :
    |χ (width d h y*t)^2 * f (d.atR y (width d h y*t)) - F t| ≤ h * bound B C a ρ t := by
  have hn := hl.1 hy
  have hp : 0 ≤ C := (abs_nonneg _).trans (hF 0)
  have h₁ := (loss_major hc.pos hb.pos).pos t
  have h₂ := (loss_major hρ.1 hb.pos).pos t
  let r := width d h y*t
  change |χ r^2 * f (d.atR y r) - F t| ≤ _
  by_cases hr : |r| ≤ ρ
  · have he := hs.2.1 _ (NormalGap.ray_mem hd hn (abs_le.mp (hr.trans hρ.2.le)))
    have hq : |χ r ^ 2 * f (d.atR y r) - f (d.atR y r)| ≤ h * loss a B t * C := by
      rw [← sub_one_mul,abs_mul,abs_sub_comm]
      exact mul_le_mul (hc.loss_bound hd hb hn hh t) he (abs_nonneg _) (by positivity)
    unfold bound
    refine (abs_sub_le _ (f (d.atR y r)) _).trans ?_
    linarith only [hq,hs.2.2 y hy t hr,show 0 ≤ h * C * loss ρ B t by positivity]
  have he : |χ r ^ 2 * f (d.atR y r)| ≤ C := by
    by_cases hz : χ r = 0
    · simpa [hz] using hp
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc.sq r)).trans
      (hs.2.1 _ (NormalGap.ray_mem hd hn (supported hc.cut hz)))
  have hm : 1 ≤ h * loss ρ B t := by
    rw [loss,mul_left_comm h,(one_le_inv_mul₀ hρ.1)]
    have hlt : ρ < |width d h y*t| := not_le.mp hr
    rw [width_mul,abs_mul,abs_of_pos hh] at hlt
    exact hlt.le.trans (mul_le_mul_of_nonneg_left (hb.arg hd hn _) hh.le)
  refine (abs_sub ..).trans ((add_le_add he (hF t)).trans ?_)
  unfold bound
  linarith only [mul_le_mul_of_nonneg_left hm hp,show 0 ≤ h*C by positivity,
    show 0 ≤ h*C*loss a B t by positivity]


end Corner.PulsePrep
