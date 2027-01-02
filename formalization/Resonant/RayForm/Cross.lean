module
public import Resonant.RayForm.Identity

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
lemma pair_bound (hf : Sized d f K) (hg : ContinuousOn g (window d)) :
    (∫ t in window d, f t * g t)^2 ≤ K * ∫ t in window d, g t ^ 2 :=
  (schwarz_window hf.cont hg).trans
    (mul_le_mul_of_nonneg_right hf.bound (integral_nonneg fun _ => sq_nonneg _))

lemma square_pair (hd : Geometry d) (hy : y ∈ d.surface) (hf : Sized d f K)
    (hg : ContinuousOn g (window d)) :
    (∫ r in window d, f r * (halfJac d y r * g r))^2 ≤ K * mass d y g := by
  have h₀ : ContinuousOn (fun r => halfJac d y r * g r) (window d) :=
    (half_cont d y).continuousOn.mul hg
  refine (pair_bound hf h₀).trans_eq (congrArg (K * ·) ?_)
  exact setIntegral_congr_fun measurableSet_Icc fun _ hr => by
    rw [mul_pow,half_sq hd hy hr]

lemma twice_sq (a b : ℝ) : (a-b)^2 ≤ 2*(a^2+b^2) := by
  linarith only [sq_nonneg (a+b)]

lemma cross (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hy : y ∈ D)
    (hc : Cut χ d.r₀) (hf : Local d f) (hh : 0 < h)
    (ho : Orth v d D χ h y f) (hb : Bounds v d D U χ K h) (l : ℝ) :
    (∫ r in window d, form d U h l y (kernel v d χ h y) f r)^2 ≤
      2*K*h^2 * (energy d h y f + mass d y f) := by
  have h₁ := square_pair hd (hl.1 hy) (hb.left y hy) hf.cont
  have h₂ := square_pair hd (hl.1 hy) (hb.right y hy)
    (show ContinuousOn (fun r => h * deriv f r) (window d) from continuousOn_const.mul hf.slope)
  have he : mass d y (fun r => h * deriv f r) = energy d h y f := by
    simp only [mass,energy,mul_pow]
  rw [he] at h₂
  rw [integrate hv hd hl hy hc hf hh ho hb,mul_pow]
  exact (mul_le_mul_of_nonneg_left ((twice_sq ..).trans (mul_le_mul_of_nonneg_left
    (add_le_add h₁ h₂) (by norm_num))) (sq_nonneg _)).trans_eq (by ring)

def amplitude (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (ψ : Field N) (y : E N) :=
  compressed v d χ h ψ y / Real.sqrt (amount v d χ h y)

lemma projected_at (T : Collar d) (hl : Label d D) (hy : y ∈ D) (hr : r ∈ window d) :
    trace d y (Compression.project T D v χ h ψ) r =
      kernel v d χ h y r * amplitude v d χ h ψ y := by
  rw [trace,Compression.project,lift_at T hl hy hr,atom,kernel,amplitude,halfJac]
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma amplitude_le (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hu : ClassicalField d ψ)
    (ha : 1/2 ≤ amount v d χ h y) :
    amplitude v d χ h ψ y ^ 2 ≤ 2 * mass d y (trace d y ψ) := by
  have hp := amount_pos hv hd hc hh hy
  have hi : Sized d (shape v d χ h y) (amount v d χ h y) :=
    ⟨(shape_cont hv hc).continuousOn,le_rfl⟩
  have he := square_pair hd hy hi (trace_local hd hy hu).cont
  have he' : coeff v d χ h ψ y ^ 2 ≤ amount v d χ h y * mass d y (trace d y ψ) := by
    simpa only [trace,halfJac,coeff,mul_assoc] using he
  rw [amplitude,compressed_eq hc hh,div_pow,div_pow,Real.sq_sqrt hp.le]
  refine ((div_le_iff₀ hp).mpr ?_)
  rw [div_le_iff₀ hp]
  refine he'.trans ?_
  have hn := mass_nonneg hd hy (trace d y ψ)
  nlinarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hp.le hn)]


end Corner.RayForm
