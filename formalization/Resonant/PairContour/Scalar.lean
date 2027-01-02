module
public import Resonant.PairContour.Form

@[expose] public noncomputable section
namespace Corner.PairContour
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {S : Scale} {P Q : Problem S} {R : Resolution P}
  {u w y f g : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε γ : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
  {p q : Strip.Plane} {l : ℤ} {σ : Bool} {z ξ : ℂ} {e : Meridian.H}

open Variation
open scoped Real

lemma scalar (hr : 0 < r) (hz : ‖z‖ ≠ r) :
    ((2 * π:ℂ)⁻¹) * (∫ θ in angles, point r θ * (point r θ - z)⁻¹) =
      if ‖z‖ < r then 1 else 0 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  split_ifs with hi
  · have hh := (cauchy (f := fun _ => 1) hr hi (fun _ _ => analyticAt_const)).2
    simp only [mul_one] at hh
    rw [hh,inv_mul_cancel₀ (mul_ne_zero (by norm_num) hπ)]
  · have hl : r < ‖z‖ := lt_of_le_of_ne (le_of_not_gt hi) hz.symm
    have ha : AnalyticOnNhd ℂ (fun w => w * (w-z)⁻¹) (closedBall 0 r) := by
      intro w hw
      have h : w - z ≠ 0 := sub_ne_zero.mpr fun he => by
        rw [he,mem_closedBall,dist_zero_right] at hw
        exact hl.not_ge hw
      exact analyticAt_id.mul ((analyticAt_id.sub analyticAt_const).inv h)
    have hh := (cauchy hr (w := 0) (by rwa [norm_zero]) ha).2
    have he (θ : ℝ) : point r θ * (point r θ - 0)⁻¹ = 1 := by
      rw [sub_zero,mul_inv_cancel₀ (norm_pos_iff.mp (by rwa [point_norm hr]))]
    simp only [he,one_mul,zero_mul,mul_zero] at hh
    rw [hh,mul_zero]

lemma dist (a b : ℝ) : ‖(b:ℂ) - (a:ℂ)‖ = |b-a| := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

def Off (R : Resolution P) (a r : ℝ) := ∀ i, |R.val i - a| ≠ r

lemma Off.avoids (ho : Off R a r) (hr : 0 < r) (θ : ℝ) (i : ℕ) :
    (R.val i : ℂ) ≠ (a:ℂ) + point r θ := by
  intro he
  apply ho i
  rw [← dist,he,add_sub_cancel_left,point_norm hr]

lemma Off.inv (ho : Off R a r) (hr : 0 < r) (θ : ℝ) :
    (form P.T ((a:ℂ) + point r θ)).IsInvertible :=
  inverse R (ho.avoids hr θ)

end Corner.PairContour
