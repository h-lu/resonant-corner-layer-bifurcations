module
public import Resonant.RayForm.Cross

@[expose] public noncomputable section
namespace Corner.RayForm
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
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
def scalar (v : Normal) (d : Data N) (D : Set (E N)) (χ : Line) (h : ℝ) (ψ : Field N)
    (y : E N) := if y ∈ D then amplitude v d χ h ψ y else 0

lemma projection (T : Collar d) (hl : Label d D) (hy : y ∈ d.surface) (hr : r ∈ window d) :
    trace d y (Compression.project T D v χ h ψ) r =
      kernel v d χ h y r * scalar v d D χ h ψ y := by
  by_cases he : y ∈ D
  · rw [scalar,ite_eq_left he,projected_at T hl he hr]
  have hm : d.atR y r ∉ d.tube D (window d) := by
    rintro ⟨z,hz,t,ht,eq⟩
    have hπ := congrArg T.π eq
    rw [(T.inverse y hy r (short T hr)).2,(T.inverse _ (hl.1 hz) _ (short T ht)).2] at hπ
    exact he (hπ.symm ▸ hz)
  rw [trace,Compression.project,lift_out T hm,scalar,ite_eq_right he,mul_zero]

lemma derivative_eq (hd : Geometry d) (hf : Local d f) (hg : Local d g)
    (he : EqOn f g (window d)) (hr : r ∈ window d) : deriv f r = deriv g r := by
  have hu : UniqueDiffOn ℝ (window d) := uniqueDiffOn_Icc (neg_lt_self hd.tube.1)
  rw [← ((hf r hr).differentiableAt one_ne_zero).derivWithin (hu _ hr),
    ← ((hg r hr).differentiableAt one_ne_zero).derivWithin (hu _ hr),
    derivWithin_congr he (he hr)]

lemma projection_slope (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hy : y ∈ d.surface) (hc : Cut χ d.r₀) (hh : 0 < h) (hψ : ClassicalField d ψ)
    (hr : r ∈ window d) :
    deriv (trace d y (Compression.project T D v χ h ψ)) r =
      deriv (kernel v d χ h y) r * scalar v d D χ h ψ y := by
  have hk := kernel_local hv hd hy hc h
  have hf := trace_local hd hy (project_reg hv hd T hl hc hh hψ)
  have hg : Local d (fun t => kernel v d χ h y t * scalar v d D χ h ψ y) :=
    fun t ht => (hk t ht).mul contDiffAt_const
  rw [derivative_eq hd hf hg (fun _ ht => projection T hl hy ht) hr]
  exact (((hk r hr).differentiableAt one_ne_zero).hasDerivAt.mul_const _).deriv

lemma factor (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hy : y ∈ d.surface) (hc : Cut χ d.r₀) (hh : 0 < h) (hψ : ClassicalField d ψ)
    (f : Line) :
    (∫ r in window d, form d U h l y (trace d y (Compression.project T D v χ h ψ)) f r) =
      scalar v d D χ h ψ y * ∫ r in window d, form d U h l y (kernel v d χ h y) f r := by
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr
  simp only [form,projection_slope hv hd T hl hy hc hh hψ hr,projection T hl hy hr]
  ring

lemma cross_bound (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hy : y ∈ d.surface) (hc : Cut χ d.r₀) (hh : 0 < h) (hψ : ClassicalField d ψ)
    (ha : 1/2 ≤ amount v d χ h y) (hb : Bounds v d D U χ K h)
    (hf : Local d f) (ho : Orth v d D χ h y f) (l : ℝ) :
    (∫ r in window d, form d U h l y (trace d y (Compression.project T D v χ h ψ)) f r)^2 ≤
      4*K*h^2 * mass d y (trace d y ψ) * (energy d h y f + mass d y f) := by
  rw [factor hv hd T hl hy hc hh hψ,mul_pow,scalar]
  by_cases hx : y ∈ D
  · rw [ite_eq_left hx]
    refine (mul_le_mul (amplitude_le hv hd hy hc hh hψ ha) (cross hv hd hl hx hc hf hh ho hb l)
      (sq_nonneg _) (mul_nonneg (by norm_num) (mass_nonneg hd hy _))).trans_eq ?_
    ring
  rw [ite_eq_right hx,zero_pow (by decide : 2 ≠ 0),zero_mul]
  have := hb.pos
  have := mass_nonneg hd hy (trace d y ψ)
  have := energy_nonneg hd hy h f
  have := mass_nonneg hd hy f
  positivity


end Corner.RayForm
