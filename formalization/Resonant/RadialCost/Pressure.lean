module
public import Resonant.TangentCost.Trial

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

def coef (d : Data N) (p : E N × ℝ) := connection d p (0,1)
def ell (d : Data N) (y : E N) (t : ℝ) := coef d (y,t)

def pressure (d : Data N) (χ : Line) (y : E N) (r : ℝ) :=
  deriv χ r ^ 2 + (deriv (ell d y) r + ell d y r ^ 2) * χ r ^ 2

lemma smooth (hd : Geometry d) (hy : y ∈ d.surface) (hr : r ∈ window d) :
    ContDiffAt ℝ 1 (coef d) (y,r) :=
  (RayMoment.smooth hd hy hr).clm_apply contDiffAt_const

lemma local_ell (hd : Geometry d) (hy : y ∈ d.surface) : Local d (ell d y) :=
  fun r hr => (smooth hd hy hr).comp (f := fun t => (y,t)) r
    (contDiffAt_const.prodMk contDiffAt_id)

lemma vertical (hd : Geometry d) (hy : y ∈ d.surface) (hr : r ∈ window d) :
    ell d y r = logarithmic d y r := RayMoment.vertical hd hy hr

lemma ell_bound (hd : Geometry d) :
    ∃ C > 0, ∀ y ∈ d.surface, ∀ r ∈ window d, |deriv (ell d y) r| ≤ C := by
  have ht : ContinuousOn (fderiv ℝ (coef d)) (d.surface ×ˢ window d) :=
    fun _ hx => ((smooth hd hx.1 hx.2).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨C,hc⟩ := (hd.surface_compact.prod isCompact_Icc).exists_bound_of_continuousOn ht
  refine ⟨|C|+1,by positivity,fun y hy r hr => ?_⟩
  have he : deriv (ell d y) r = fderiv ℝ (coef d) (y,r) (0,1) :=
    (((smooth hd hy hr).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r y).prodMk (hasDerivAt_id' r))).deriv
  rw [he,← Real.norm_eq_abs]
  refine ((fderiv ℝ (coef d) (y,r)).le_opNorm (0,1)).trans ?_
  simpa [Prod.norm_def] using (hc (y,r) ⟨hy,hr⟩).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))

lemma cont (hd : Geometry d) (hy : y ∈ d.surface) (hc : Cut χ d.r₀) :
    ContinuousOn (pressure d χ y) (window d) :=
  ((hc.2.1.continuous_deriv (by simp)).continuousOn.pow 2).add
    (((local_ell hd hy).slope.add ((local_ell hd hy).cont.pow 2)).mul
      (hc.2.1.continuous.continuousOn.pow 2))

lemma bound (hd : Geometry d) (hc : Cutoff χ d.r₀ a) :
    ∃ K > 0, ∀ y ∈ d.surface, ∀ r ∈ window d, |pressure d χ y r| ≤ K := by
  obtain ⟨B,hb⟩ := jac_bound hd
  obtain ⟨C,hC,hc'⟩ := ell_bound hd
  obtain ⟨A,_,ha⟩ := cut_deriv hc.cut
  refine ⟨A^2 + (C + B^2),by positivity,fun y hy r hr => ?_⟩
  have he := log_bound hd hy hb r hr
  unfold pressure
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha _) _
  rw [abs_mul,abs_pow]
  refine (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (hc.bound r))).trans ?_
  refine (abs_add_le ..).trans (add_le_add (hc' _ hy _ hr) ?_)
  rw [abs_pow,vertical hd hy hr]
  exact pow_le_pow_left₀ (abs_nonneg _) he _

end Corner.RadialCost
