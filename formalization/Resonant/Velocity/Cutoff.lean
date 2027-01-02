module
public import Resonant.Velocity.Scales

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
structure Cutoff (χ : Line) (R a : ℝ) : Prop where
  cut : Cut χ R
  pos : 0 < a
  on : ∀ t, |t| ≤ a → χ t = 1
  bound : ∀ t, |χ t| ≤ 1

lemma cutoff (ha : 0 < a) (hg : RefBuild.Gate χ a b) (hb : b < d.r₀) :
    Cutoff χ d.r₀ a := by
  refine ⟨⟨ha.trans (hg.tight.trans hb),hg.reg,?_,?_⟩,ha,hg.on,fun t => ?_⟩
  · filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr ha) ha] with t ht
    exact hg.on t (abs_le.mpr ht)
  · have hs : tsupport χ ⊆ Icc (-b) b := by
      apply closure_minimal _ isClosed_Icc
      exact fun t ht => abs_le.mp (le_of_not_gt fun he => ht (hg.out t he.le))
    exact fun _ ht => abs_lt.mp ((abs_le.mpr (hs ht)).trans_lt hb)
  rw [abs_of_nonneg (hg.lo t)]
  exact hg.hi t

lemma Cutoff.sq (hc : Cutoff χ d.r₀ a) (r : ℝ) : χ r ^ 2 ≤ 1 := by
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hc.bound _) 2).trans (by norm_num)

lemma Cutoff.deviation (hc : Cutoff χ d.r₀ a) (r : ℝ) :
    |1 - χ r ^ 2| ≤ a⁻¹ * |r| := by
  by_cases he : |r| ≤ a
  · rw [hc.on r he,one_pow,sub_self,abs_zero]
    exact mul_nonneg (inv_nonneg.mpr hc.pos.le) (abs_nonneg _)
  rw [abs_of_nonneg (sub_nonneg.mpr (hc.sq _))]
  exact (sub_le_self _ (sq_nonneg _)).trans ((one_le_inv_mul₀ hc.pos).mpr (le_of_not_ge he))

lemma cutoff_int (hv : Calibrated v) (hc : Cutoff χ d.r₀ a) (p : ℝ) :
    Integrable (fun t => χ (p*t)^2 * v.φ t ^ 2) := by
  have hF : Continuous (fun t => χ (p*t)^2 * v.φ t ^ 2) :=
    ((hc.cut.2.1.continuous.comp (continuous_const.mul continuous_id)).pow _).mul
      (hv.smooth.continuous.pow _)
  refine hv.mode.2.1.mono' hF.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) (hc.sq _)

def loss (a B t : ℝ) := a⁻¹ * (B * |t|)

lemma loss_major (ha : 0 < a) (hb : 0 < B) : Major (loss a B) :=
  (Major.const (inv_pos.mpr ha).le).mul ((Major.const hb.le).mul Major.coord)

lemma Cutoff.loss_bound (hc : Cutoff χ d.r₀ a) (hd : Geometry d) (hb : Scales d B)
    (hy : y ∈ d.surface) (hh : 0 < h) (t : ℝ) :
    |1 - χ (width d h y*t)^2| ≤ h * loss a B t := by
  refine (hc.deviation _).trans ?_
  rw [width_mul,abs_mul,abs_of_pos hh,loss,mul_left_comm h]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hb.arg hd hy t) hh.le) (inv_pos.mpr hc.pos).le



lemma amount_bound (hv : Calibrated v) (hd : Geometry d) (hc : Cutoff χ d.r₀ a)
    (hb : Scales d B) (hy : y ∈ d.surface) (hh : 0 < h) :
    |1 - amount v d χ h y| ≤ h * Major.cost v (loss a B) := by
  have he := (loss_major hc.pos hb.pos).estimate hv (hc.loss_bound hd hb hy hh)
  simp only [sub_mul,one_mul,integral_sub hv.mode.2.1 (cutoff_int hv hc _),
    hv.mode.2.2.1] at he
  rwa [scaled_amount hd hy hc.cut hh]

lemma uniform_amount (hv : Calibrated v) (hd : Geometry d) (hc : Cutoff χ d.r₀ a) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ d.surface, 1/2 ≤ amount v d χ h y := by
  obtain ⟨B,hb⟩ := scales hd
  have ht : Tendsto (fun h => h * Major.cost v (loss a B)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).mul_const (Major.cost v (loss a B))
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    self_mem_nhdsWithin] with h he hh y hy
  have hm := (abs_le.mp (amount_bound hv hd hc hb hy hh)).2
  linarith only [hm,show h * Major.cost v (loss a B) < 1/2 from he]


end Corner.Velocity
