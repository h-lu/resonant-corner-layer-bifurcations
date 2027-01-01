module
public import Resonant.Velocity.Outer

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
def errors (v : Normal) (B a A M C t : ℝ) :=
  core B A M t + outside v B C t + loss a B t * (B^2 * |density v t|)

lemma errors_major (hv : Calibrated v) (hb : 0 < B) (ha : 0 < a) (hA : 0 < A)
    (hm : 0 < M) (hC : 0 < C) : Major (errors v B a A M C) :=
  ((core_major hb hA hm).add (outside_major hv hb hC)).add
    ((loss_major ha hb).mul ((Major.const (sq_nonneg B)).mul (Major.density_abs hv)))

lemma before_cut (hv : Calibrated v) (hD : Label d D) (he : Expansion v d D U W)
    (hu : Virial.Control d U c C A h) (hj : Jets d U W M h) (hb : Scales d B) (hy : y ∈ D)
    (ht : width d h y*t ∈ window d) :
    |centered v d U h y (width d h y*t) + Zoom.root d y ^ 2 * density v t| ≤
      h * (core B A M t + outside v B C t) := by
  rcases le_or_gt |width d h y*t| (Real.sqrt h) with hs|hs
  · exact (core_bound hv hD he hu hj hb hy hs).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right ((outside_major hv hb.pos hu.large).pos t)) hu.pos.le)
  exact (outer_bound hv hu hb (hD.1 hy) ht hs).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left ((core_major hb.pos hu.inner hj.pos).pos t)) hu.pos.le)

lemma after_cut (hv : Calibrated v) (hD : Label d D) (he : Expansion v d D U W)
    (hu : Virial.Control d U c C A h) (hj : Jets d U W M h) (hb : Scales d B) (hy : y ∈ D)
    (hc : Cutoff χ d.r₀ a) (t : ℝ) :
    |χ (width d h y*t)^2 * centered v d U h y (width d h y*t) +
        Zoom.root d y ^ 2 * density v t| ≤ h * errors v B a A M C t := by
  let r := width d h y*t
  let Δ := Zoom.root d y ^ 2 * density v t
  let X := centered v d U h y r
  have hf : |χ r ^ 2 * (X + Δ)| ≤ h * (core B A M t + outside v B C t) := by
    by_cases hz : χ r = 0
    · simpa [hz] using mul_nonneg hu.pos.le (add_nonneg
        ((core_major hb.pos hu.inner hj.pos).pos t) ((outside_major hv hb.pos hu.large).pos t))
    rw [abs_mul,abs_of_nonneg (sq_nonneg (χ r))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc.sq _)).trans
      (before_cut hv hD he hu hj hb hy (supported hc.cut hz))
  have hg : |Δ| ≤ B^2 * |density v t| := by
    rw [show Δ = _ from rfl,abs_mul,abs_of_nonneg (sq_nonneg (Zoom.root d y))]
    exact mul_le_mul_of_nonneg_right (root_bound hu.geom hb (hD.1 hy)) (abs_nonneg _)
  have hl := hc.loss_bound hu.geom hb (hD.1 hy) hu.pos t
  have hq := (abs_mul (1-χ r^2) Δ).trans_le
    (mul_le_mul hl hg (abs_nonneg _) (mul_nonneg hu.pos.le ((loss_major hc.pos hb.pos).pos _)))
  change |χ r^2 * X + Δ| ≤ _
  rw [show χ r^2 * X + Δ = χ r^2*(X+Δ)+(1-χ r^2)*Δ by ring]
  exact (abs_add_le ..).trans ((add_le_add hf hq).trans_eq (by unfold errors; ring))

lemma mod_cont (hu : Virial.Control d U c C A h) :
    ContinuousOn (modifier d U h) d.closed :=
  hu.reg.drift_cont.sub (continuousOn_const.mul hu.potential)

lemma centered_cont (hu : Virial.Control d U c C A h) (hy : y ∈ d.surface) :
    ContinuousOn (centered v d U h y) (window d) :=
  (radial_cont hu.geom hy (mod_cont hu)).sub continuousOn_const



theorem uniform_centered (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (hu : Reference v d D U) (hc : Cutoff χ d.r₀ a) :
    ∃ L > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ D,
      |average v d χ h y (centered v d U h y)| ≤ L*h := by
  obtain ⟨W,he⟩ := hu.2.2.2.1
  obtain ⟨c,_,C,hC,A,hA,hr⟩ := Virial.control hd hu
  obtain ⟨B,hb⟩ := scales hd
  obtain ⟨M,hM,hj⟩ := jets he
  have hg := errors_major hv hb.pos hc.pos hA hM hC
  have hp := hg.nonneg v
  refine ⟨2 * Major.cost v (errors v B a A M C) + 1,by linarith,?_⟩
  filter_upwards [hr,hj,uniform_amount hv hd hc] with h hr hj hl y hy
  exact (centered_bound hv hd (hD.1 hy) hc hr.pos (hl _ (hD.1 hy))
    (centered_cont hr (hD.1 hy)) hg (after_cut hv hD he hr hj hb hy hc)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.pos.le)


end Corner.Velocity
