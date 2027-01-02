module
public import Resonant.RadialCost.Jet

@[expose] public noncomputable section
namespace Corner.RadialCost
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
open Physical Outside Compression Velocity NormalGap RayForm
open SliceForm (tang tang_inner field size dot physical flat left right)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {u ψ p q : Field N} {U : Family N} {X Y : ℝ → E N} {χ η f g F G : Line}
  {v : Normal} {W : Coeff N} {r s t a b c h C B K M A L ε δ l R : ℝ} {i j m : ℕ}
open RayMoment (Row connection)
open TangentCost (trial)
variable {P Q : ℝ} {F₀ : E N → Line}

def coarse (v : Normal) (B C P L t : ℝ) :=
  (B*|t|)^2 * (modelLoss v B C P t + 2 * L * radius B t)

def budget (v : Normal) (a B C P L M t : ℝ) :=
  M * radius B t ^ 3 + coarse v B C P L t + loss a B t * (2*L*radius B t)

lemma budget_major (hv : Calibrated v) (ha : 0 < a) (hb : 0 < B) (hc : 0 < C)
    (hp : 0 < P) (hl : 0 < L) (hm : 0 < M) : Major (budget v a B C P L M) := by
  have hr := major B hb
  have hs := (Major.const (show 0 ≤ 2*L by positivity)).mul hr
  exact (((Major.const hm.le).mul (hr.pow 3)).add (((RayMoment.major hb).pow 2).mul
    ((model_major hv hb hc hp).add hs))).add ((loss_major ha hb).mul hs)

lemma far (hb : Scales d B) (hl : Label d D) (hy : y ∈ D)
    (ho : Order v d D U W L M h) (hu : Virial.Control d U c C A h)
    (hj : Velocity.Jets d U W P h)
    (hr : width d h y*t ∈ window d) (hs : Real.sqrt h < |width d h y*t|) :
    |defect v d D U h y (width d h y*t) - h * center d W y t| ≤
      h^2 * coarse v B C P L t := by
  have hh := hu.pos
  have hp := root_pos hu.geom (hl.1 hy)
  have he := error_le hl ho.exp hu hj hb hy hr
  rw [mismatch,show Zoom.root d y / h * (width d h y*t) = t by unfold width; field_simp,
    abs_div,abs_of_pos hh,div_le_iff₀ hh,mul_comm _ h] at he
  have ht := tail_factor hu.geom hb (hl.1 hy) hh hs
  have hd : |defect v d D U h y (width d h y*t)| ≤ h * modelLoss v B C P t := he
  have hq : |h * center d W y t| ≤ h * (2*L*radius B t) := by
    rw [abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (center_le hu.geom hb (hl.1 hy) ho _) hh.le
  refine (abs_sub ..).trans ?_
  refine (le_mul_of_one_le_left (by positivity) ht).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hd hq) (by positivity)).trans_eq ?_)
  unfold coarse
  ring

lemma point (hv : Calibrated v) (hc : Cutoff χ d.r₀ a) (hb : Scales d B)
    (hl : Label d D) (hy : y ∈ D) (ho : Order v d D U W L M h)
    (hu : Virial.Control d U c C A h) (hj : Velocity.Jets d U W P h) (t : ℝ) :
    |χ (width d h y*t)^2 * defect v d D U h y (width d h y*t) - h * center d W y t| ≤
      h^2 * budget v a B C P L M t := by
  have hh := hu.pos
  have hr := (major B hb.pos).pos t
  have hm := ho.mp
  have hl' := ho.lp
  have hV := (model_major hv hb.pos hu.large hj.pos).pos t
  have hs : 0 ≤ coarse v B C P L t := by unfold coarse; positivity
  let r := width d h y*t
  let f := defect v d D U h y r
  let g := h * center d W y t
  have he : |χ r ^ 2 * (f-g)| ≤ h^2 * (M * radius B t ^ 3 + coarse v B C P L t) := by
    by_cases hz : χ r = 0
    · rw [hz,zero_pow (by decide : 2 ≠ 0),zero_mul,abs_zero]
      positivity
    rw [abs_mul,abs_of_nonneg (sq_nonneg (χ r))]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hc.sq _)).trans ?_
    rcases le_or_gt |r| (Real.sqrt h) with h₁|h₁
    · exact (near hu.geom hb (hl.1 hy) ho hh h₁).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs) (sq_nonneg _))
    exact (far hb hl hy ho hu hj (supported hc.cut hz) h₁).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))
  have hg : |(1 - χ r^2)*g| ≤ h^2 * (loss a B t * (2*L*radius B t)) := by
    rw [abs_mul,show |g| = h * |center d W y t| by unfold g; rw [abs_mul,abs_of_pos hh]]
    have hn := (loss_major hc.pos hb.pos).pos t
    exact (mul_le_mul (hc.loss_bound hu.geom hb (hl.1 hy) hh t)
      (mul_le_mul_of_nonneg_left (center_le hu.geom hb (hl.1 hy) ho _) hh.le)
      (by positivity) (by positivity)).trans_eq (by ring)
  change |χ r^2 * f - g| ≤ _
  rw [show χ r^2 * f - g = χ r^2 * (f-g) - (1-χ r^2)*g by ring,budget,mul_add (h^2)]
  exact (abs_sub ..).trans (add_le_add he hg)

end Corner.RadialCost
