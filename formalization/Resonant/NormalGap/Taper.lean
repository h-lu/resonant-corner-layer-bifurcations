module
public import Resonant.NormalGap.Jacobian
public import Resonant.NormalGap.Leakage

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
lemma cut_compact (hc : Cut χ d.r₀) : HasCompactSupport χ :=
  HasCompactSupport.intro (K := window d) isCompact_Icc fun _ ht =>
    RefBuild.cut_off hc (le_of_not_ge fun h => ht (abs_le.mp h))

lemma bounded (hf : Continuous f) (hk : HasCompactSupport f) :
    ∃ A > 0, ∀ t, |f t| ≤ A := by
  obtain ⟨A,ha⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|A| + 1,by positivity,fun t => ?_⟩
  by_cases ht : f t = 0
  · rw [ht,abs_zero]; positivity
  exact (ha _ (subset_tsupport _ ht)).trans ((le_abs_self _).trans
    (le_add_of_nonneg_right zero_le_one))

lemma cut_deriv (hc : Cut χ d.r₀) : ∃ A > 0, ∀ t, |deriv χ t| ≤ A :=
  bounded (hc.2.1.continuous_deriv (by simp)) (cut_compact hc).deriv

lemma taper_reg (hc : Cut χ d.r₀) (ρ h : ℝ) : ContDiff ℝ ∞ (taper χ ρ h) :=
  hc.2.1.comp (contDiff_const.mul (contDiff_id.div_const _))

lemma taper_bound (hc : Cutoff χ d.r₀ a) (ρ h r : ℝ) : |taper χ ρ h r| ≤ 1 := hc.bound _

lemma taper_deriv (hc : Cut χ d.r₀) (hh : 0 < h) (ρ r : ℝ) :
    h * deriv (taper χ ρ h) r = ρ * deriv χ (ρ*(r/h)) := by
  have h₁ := ((hasDerivAt_id' r).div_const h).const_mul ρ
  unfold taper
  erw [((hc.2.1.differentiable (by simp) _).hasDerivAt.comp r h₁).deriv]
  field_simp

lemma taper_support (hc : Cut χ d.r₀) (hh : 0 < h) (hp : h < ρ) :
    tsupport (taper χ ρ h) ⊆ Ioo (-d.r₀) d.r₀ := by
  have hρ := hh.trans hp
  have hs : tsupport (taper χ ρ h) ⊆ (fun r => ρ*(r/h)) ⁻¹' window d := by
    refine closure_minimal ?_ (isClosed_Icc.preimage (continuous_const.mul
      (continuous_id.div_const _)))
    exact fun _ hx => Ioo_subset_Icc_self (hc.2.2.2 (subset_tsupport _ hx))
  intro r hr
  have hl : |ρ*(r/h)| ≤ d.r₀ := abs_le.mpr (hs hr)
  rw [abs_mul,abs_of_pos hρ,abs_div,abs_of_pos hh,← mul_div_assoc,div_le_iff₀ hh] at hl
  have hm := mul_lt_mul_of_pos_left hp hc.1
  exact abs_lt.mp ((mul_lt_mul_iff_right₀ hρ).mp (hl.trans_lt (hm.trans_eq (mul_comm ..))))

def localized (d : Data N) (y : E N) (k : Line) (r : ℝ) := k r * halfJac d y r

lemma taper_cost (hd : Geometry d) (hy : y ∈ d.surface) (hr : r ∈ window d)
    (hc : Cutoff χ d.r₀ a) (hb : JacBound d C) (ha : ∀ t, |deriv χ t| ≤ A)
    (hh : 0 < h) (hp : 0 < ρ) :
    h * |deriv (localized d y (taper χ ρ h)) r| ≤
      (ρ*A + h*C) * halfJac d y r := by
  have hj := half_pos hd hy hr
  have h₁ : h * |deriv (taper χ ρ h) r| ≤ ρ*A := by
    rw [← abs_of_pos hh,← abs_mul,abs_of_pos hh,taper_deriv hc.cut hh,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (ha _) hp.le
  have h₂ := (mul_le_of_le_one_left (abs_nonneg (deriv (halfJac d y) r))
    (taper_bound hc ρ h r)).trans (hb.radial hd hy hr)
  have hk := (taper_reg hc.cut ρ h).differentiable (by simp) r
  have hj' := (half_reg hd hy hr).differentiableAt (by decide)
  unfold localized
  rw [deriv_fun_mul hk hj']
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) hh.le).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hj,mul_add,add_mul,← mul_assoc h _ (halfJac d y r),mul_assoc h C]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ hj.le)
    (mul_le_mul_of_nonneg_left h₂ hh.le)


end Corner.NormalGap
