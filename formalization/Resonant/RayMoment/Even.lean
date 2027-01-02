module
public import Resonant.Effective.Potential
public import Resonant.SliceForm.Global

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

lemma even_cut (hd : Geometry d) :
    ∃ χ a, Cutoff χ d.r₀ a ∧ Function.Even χ := by
  obtain ⟨a,ha,ha'⟩ := exists_between hd.tube.1
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  obtain ⟨η,hη⟩ := RefBuild.gate_exists ha hb
  let χ := fun t => η t * η (-t)
  have hg : RefBuild.Gate χ a b :=
    ⟨hη.reg.mul (hη.reg.comp contDiff_id.neg),hb,
      fun _ => mul_nonneg (hη.lo _) (hη.lo _),
      fun _ => (mul_le_of_le_one_right (hη.lo _) (hη.hi _)).trans (hη.hi _),
      fun t ht => by simp only [χ,hη.on t ht,hη.on (-t) (by rwa [abs_neg]),one_mul],
      fun t ht => by simp only [χ,hη.out t ht,zero_mul]⟩
  exact ⟨χ,a,cutoff ha hg hb',fun t => by simp only [χ,neg_neg,mul_comm]⟩

lemma first (hv : Calibrated v) (hc : Cut χ d.r₀) (he : Function.Even χ)
    (y : E N) (h : ℝ) :
    (∫ t in window d, t * shape v d χ h y t ^ 2) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
    rw [shape_off hc ht]; ring)]
  let f := fun t => t * shape v d χ h y t ^ 2
  have hh : (fun t => f (-t)) = fun t => -f t := by
    funext t
    simp only [f,shape,fiber,he t,neg_div,mul_neg,hv.even _,neg_mul]
  have hz := integral_neg_eq_self f volume
  rw [hh,integral_neg] at hz
  exact neg_eq_self.mp hz

lemma scaled (hd : Geometry d) (hy : y ∈ d.surface) (hh : 0 < h)
    (hc : Cut χ d.r₀) (v : Normal) (F : Line) :
    (∫ r in window d, F r * shape v d χ h y r ^ 2) =
      ∫ t, (χ (width d h y*t)^2 * F (width d h y*t)) * v.φ t^2 := by
  rw [rescale (width_pos hd hh hy) _ (fun t ht => by simp [shape_off hc ht])]
  apply integral_congr_ae
  filter_upwards with t
  linear_combination F (width d h y*t) * square_scaled hd hy hh χ v t

end Corner.RayMoment
