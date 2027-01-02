module
public import Resonant.PulsePrep.Green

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
variable {A : Frame d D ρ} {u : Field N} {P : Coeff N} {α β : ℝ}

def profile (v : Normal) (χ : Line) := fun t => -2 * v.lower t * χ t

lemma profile_mean (hv : Calibrated v) (ht : PulseTests v χ₁ χ₂ d₀ J₂) :
    Mean v (profile v χ₁) d₀ := by
  refine ⟨(continuous_const.mul hv.1.1.continuous).mul (ht.1 χ₁ (by simp)).1.continuous,?_⟩
  rw [ht.2.2.1,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => by unfold profile; ring)

lemma read_first (hd : Geometry d) (hl : Label d D) (A : Frame d D ρ)
    (hy : y ∈ D) (hh : 0 < h) (ht : |width d h y*t| ≤ ρ) :
    A.first χ h 1 (d.atR y (width d h y*t)) = (Zoom.root d y ^ 2)⁻¹ * χ t := by
  have ha := read_coord hl A.outerCut A.tube hy (ht.trans A.inner.lt.le)
  have hg := A.inner.on _ ⟨y,hy,_,abs_le.mp ht,rfl⟩
  have hp := hd.positive _ (hl.1 hy)
  have he : d.κ y ^ (-2/3:ℝ) = (Zoom.root d y ^ 2)⁻¹ := by
    rw [root_sq hd (hl.1 hy),← Real.rpow_neg hp.le,neg_div]
  have hq : d.κ y ^ (1/3:ℝ)*(width d h y*t)/h = t := by
    have hq := root_pos hd (hl.1 hy)
    change Zoom.root d y * _ / _ = _
    unfold width
    field_simp
  rw [Frame.first,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,Frame.factor,Annulus.rescale,Frame.phase,
    ha.1,ha.2,hg,he,hq,Pi.one_apply,one_mul,one_mul]

lemma direct_error (hd : Geometry d) (hl : Label d D) (A : Frame d D ρ)
    (he : Expansion v d D U P) (hy : y ∈ D) (hh : 0 < h) (ht : |width d h y*t| ≤ ρ) :
    direct A χ U h s (d.atR y (width d h y*t)) - profile v χ t =
      (s - jetError d U P 0 h y (scaled d y t)) * (Zoom.root d y ^ 2)⁻¹ * χ t := by
  have hq := root_pos hd (hl.1 hy)
  rw [direct,read_first hd hl A hy hh ht,profile,jet_lower hd hl he hy,width_mul,
    scaled]
  dsimp only
  rw [mul_div_cancel₀ _ hq.ne']
  field_simp
  ring

lemma active (hd : Geometry d) (hy : y ∈ d.surface)
    (hr : Radii d χ₁ χ₂ α β) (ht : χ₁ t ≠ 0) :
    |scaled d y t| ≤ β := by
  have hq := root_pos hd hy
  have he : Zoom.root d y * scaled d y t / 1 = t := by
    rw [scaled,mul_div_cancel₀ _ hq.ne',div_one]
  have hi := hr.bounds χ₁ (by simp) y hy 1 one_pos (scaled d y t) (by rwa [he])
  simp only [mul_one] at hi
  rw [abs_of_pos (hr.pos.trans_le hi.1)]
  exact hi.2



def factor (B M β K : ℝ) := (1+M*(1+β^2))*B^2*K

lemma point_bound (hd : Geometry d) (hl : Label d D) (A : Frame d D ρ)
    (he : Expansion v d D U P) (hy : y ∈ D) (hh : 0 < h) (ht : |width d h y*t| ≤ ρ)
    (hs : |s| ≤ h) (hb : Scales d B) (hM : Velocity.Jets d U P M h)
    (hr : Radii d χ₁ χ₂ α β) (hk : ∀ t, |χ₁ t| ≤ K) (hβ : h*β ≤ Real.sqrt h) :
    |direct A χ₁ U h s (d.atR y (width d h y*t)) - profile v χ₁ t| ≤ h * factor B M β K := by
  have hK := (abs_nonneg _).trans (hk t)
  have hm := hM.pos
  rw [direct_error hd hl A he hy hh ht]
  by_cases hz : χ₁ t = 0
  · rw [hz,mul_zero,abs_zero]
    unfold factor
    positivity
  have ht' := active hd (hl.1 hy) hr hz
  have hj := hM.value _ (hl.1 hy) (scaled d y t) (by
    rw [abs_mul,abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left ht' hh.le).trans hβ)
  have hi := pow_le_pow_left₀ (abs_nonneg _) ht' 2
  rw [sq_abs] at hi
  have h₁ := hj.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) (by positivity))
  have h₂ : |(Zoom.root d y ^ 2)⁻¹| ≤ B^2 := by
    rw [← inv_pow,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (inv_pos.mpr (root_pos hd (hl.1 hy))).le (hb.lower _ (hl.1 hy)) 2
  rw [abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul ((abs_sub ..).trans (add_le_add hs h₁)) h₂
    (abs_nonneg _) (by positivity)) (hk t) (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold factor
  ring


end Corner.PulsePrep
