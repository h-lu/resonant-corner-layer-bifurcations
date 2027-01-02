module
public import Resonant.FormSpeed.Support

@[expose] public noncomputable section
namespace Corner.FormSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip
variable {p : Plane} {i₀ j₀ : Axis}

open Rayleigh Doublet
open scoped BoundedContinuousFunction
variable {F G : ℝ → Strip.Field} {g f : Wave} {Y Y₁ Y₂ : H} {d z x : ℝ}
  {p₁ : Ripple.Window v M} {X₀ : ℂ × ℂ}


lemma term (hv : Calibrated v) (hm : ModelSmooth M)
    (hb : Envelope.Smooth (betaZero v M)) (he : Shear.Error 1 (slope S M i₀ j₀)) (hp : 0 < d) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p : Ripple.Window v M, p.h = h →
      ∀ y : graph S.A, ∀ X, Accurate p y X d →
      |(⟪jet S h i₀ y,mult (slope S M i₀ j₀ h) (jet S h j₀ y)⟫_ℂ).re| ≤ C*h := by
  obtain ⟨A,hA,ha⟩ := on_shape hv hm hb he
  obtain ⟨B,hB,hb'⟩ := limit_size hv hm hb i₀
  refine ⟨(d+B)*(d+A),by positivity,?_⟩
  filter_upwards [ha,unit hm he,OpTime.neighborhood hm] with h hh hu hd p ht y X hX
  subst h
  have h₁ : ‖jet S p.h i₀ y‖ ≤ d+B := by
    refine (norm_le_norm_sub_add _ (rep (shape p X i₀))).trans ?_
    exact add_le_add ((hX.2 i₀).trans (mul_le_of_le_one_right hp.le p.small)) (hb' p X hX.1)
  have h₂ : ‖mult (slope S M i₀ j₀ p.h) (jet S p.h j₀ y)‖ ≤ (d+A)*p.h := by
    refine (norm_le_norm_sub_add _ (mult (slope S M i₀ j₀ p.h) (rep (shape p X j₀)))).trans ?_
    rw [← map_sub,add_mul]
    exact add_le_add ((FlatForm.mult_bound (slope_good hd S i₀ j₀) hu _).trans
      ((one_mul _).le.trans (hX.2 j₀))) (hh p X hX.1)
  rw [mul_assoc]
  exact ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..)).trans
    (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))

lemma sum_bound (hv : Calibrated v) (hm : ModelSmooth M)
    (hb : Envelope.Smooth (betaZero v M)) (he : ∀ i j, Shear.Error 1 (slope S M i j)) (hp : 0 < d) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p : Ripple.Window v M, p.h = h →
      ∀ y : graph S.A, ∀ X, Accurate p y X d → |total M h y| ≤ C*h := by
  choose A ha hg using fun i j => term hv hm hb (he i j) hp
  refine ⟨∑ i, ∑ j, A i j,Finset.sum_pos (fun i _ =>
    Finset.sum_pos (fun j _ => ha i j) Finset.univ_nonempty) Finset.univ_nonempty,?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hg i)] with h hh p ht y X hX
  simp only [total,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun j _ => hh i j p ht y X hX)


end Corner.FormSpeed
