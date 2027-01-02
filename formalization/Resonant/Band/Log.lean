module
public import Resonant.Band.Metric

@[expose] public noncomputable section
namespace Corner.Band
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Strip Trial
variable {F G : Strip.Field} {I J₀ : Axis} {p₀ : Plane}
open Asymptotics FlatForm
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]


def rescale (h : ℝ) : Plane →L[ℝ] Plane :=
  (h • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma log_eq (M : Cylinder) (h : ℝ) : logVal M h = logw M ∘ rescale h := by
  funext ⟨z,x⟩
  change Real.log (M.U (h*M.a x*z) x) = Real.log (M.U (h*z*M.a x) x)
  rw [mul_right_comm]

lemma chain (H : Strip.Frame M) :
    ∀ᶠ q in limit, ∀ p, fderiv ℝ (logVal M q.h) q.p p =
      fderiv ℝ (logw M) (loc q) (rescale q.h p) := by
  filter_upwards [near.eventually (log_smooth H).reg] with q hq p
  have ht : DifferentiableAt ℝ (logw M) (rescale q.h q.p) :=
    (hq q.p.2).differentiableAt (by simp)
  rw [log_eq,fderiv_comp _ ht (rescale q.h).differentiableAt]
  simp [ContinuousLinearMap.fderiv]
  rfl

lemma rate_z (H : Strip.Frame M) : (fun q => rateZ M q.h q.p) =O[limit] Point.h := by
  have ht := ((log_smooth H).partial (1,0)).bounded
  refine ((isBigO_refl Point.h limit).mul ht).congr' ?_ ?_
  · filter_upwards [chain H] with q hq
    rw [rateZ,hq,show rescale q.h (1,0) = q.h • ((1,0):Plane) by
      apply Prod.ext <;> simp [rescale],map_smul,smul_eq_mul]
  · filter_upwards with q
    exact mul_one _

lemma drift_h (H : Strip.Frame M) : (fun q => q.h * drift M q.p) =O[limit] E := by
  have hz : (fun q => q.p.1) =O[limit] W := isBigO_of_le limit (fun q => (zW q).trans (le_abs_self _))
  refine ((isBigO_refl Point.h limit).mul (hz.mul (slope_smooth H).bounded)).congr ?_ ?_
  · intro q
    change q.h * (q.p.1 * (deriv M.a q.p.2 / M.a q.p.2)) = _
    rw [Strip.drift,mul_div_assoc]
  · intro q
    rw [mul_one]
    rfl

lemma rate_x (H : Strip.Frame M) : (fun q => q.h * rateX M q.h q.p) =O[limit] E := by
  have ht := ((log_smooth H).partial (0,1)).bounded
  have hr := (isBigO_refl Point.h limit).mul ht
  have hu : (fun q => q.h * fderiv ℝ (logVal M q.h) q.p (0,1)) =O[limit] E := by
    refine (hr.congr' ?_ (g₂ := Point.h) (Eventually.of_forall fun q => mul_one _)).trans he
    filter_upwards [chain H] with q hq
    rw [hq,show rescale q.h (0,1) = (0,1) by apply Prod.ext <;> simp [rescale]]
  have hv := (rate_z H).trans (he.trans (et.trans t1))
  refine (hu.sub ((drift_h H).mul hv |>.congr_right (fun q => mul_one _))).congr_left ?_
  intro q
  rw [rateX,mul_sub,mul_assoc]


end Corner.Band
