module
public import Resonant.RayForm.Flux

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
def form (d : Data N) (U : Family N) (h l : ℝ) (y : E N) (g f : Line) (r : ℝ) :=
  jac d y r * (h^2 * deriv g r * deriv f r + (Z d U h (d.atR y r) - l)*g r*f r)

lemma form_int (hu : Counting.Lower d U c C h) (hy : y ∈ d.surface)
    (hg : Local d g) (hf : Local d f) (l : ℝ) :
    IntegrableOn (form d U h l y g f) (window d) :=
  win_int ((Tube.jac_cont d y).continuousOn.mul
    (((continuousOn_const.mul hg.slope).mul hf.slope).add
      ((((radial_cont hu.geom hy hu.potential).sub continuousOn_const).mul hg.cont).mul hf.cont)))

lemma flux_diff (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (hf : Local d f) (hr : r ∈ window d) (h : ℝ) :
    deriv (flux v d χ h y f) r =
      h^2 * deriv (deriv (shape v d χ h y)) r * (halfJac d y r * f r) +
        h^2 * deriv (shape v d χ h y) r *
          (deriv (halfJac d y) r * f r + halfJac d y r * deriv f r) := by
  have hs := (contDiff_infty_iff_deriv.mp (shape_smooth hv hd hy hc h)).2
  have ht := (hs.differentiable (by simp) r).hasDerivAt.const_mul (h^2)
  have hg := ((half_reg hd hy hr).differentiableAt (by decide)).hasDerivAt
  exact (ht.mul (hg.mul ((hf _ hr).differentiableAt one_ne_zero).hasDerivAt)).deriv

lemma identity (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (hf : Local d f) (hr : r ∈ window d) (hh : 0 < h) :
    form d U h l y (kernel v d χ h y) f r =
      deriv (flux v d χ h y f) r +
      h * (zeroth v d U χ h y r * (halfJac d y r * f r) -
        first v d χ h y r * (halfJac d y r * (h*deriv f r))) -
      (alpha v d y+l)*(shape v d χ h y r * halfJac d y r * f r) := by
  have hs := (shape_smooth hv hd hy hc h).differentiable (by simp) r
  have hg := (half_reg hd hy hr).differentiableAt (by decide)
  have hp := half_pos hd hy hr
  rw [form,flux_diff hv hd hy hc hf hr,zeroth,first,residual,logarithmic,← half_sq hd hy hr]
  unfold kernel
  rw [deriv_fun_div hs hg hp.ne']
  field_simp
  ring



lemma integrate (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hy : y ∈ D)
    (hc : Cut χ d.r₀) (hf : Local d f) (hh : 0 < h)
    (ho : Orth v d D χ h y f) (hb : Bounds v d D U χ K h) (l : ℝ) :
    (∫ r in window d, form d U h l y (kernel v d χ h y) f r) =
      h * ((∫ r in window d, zeroth v d U χ h y r * (halfJac d y r * f r)) -
        ∫ r in window d, first v d χ h y r * (halfJac d y r * (h*deriv f r))) := by
  have hs := hl.1 hy
  have hj := (half_cont d y).continuousOn (s := window d)
  have hi := win_int (flux_local hv hd hs hc hf h).slope
  have h₁ : IntegrableOn (fun r => zeroth v d U χ h y r * (halfJac d y r * f r)) (window d) :=
    win_int ((hb.left _ hy).cont.mul (hj.mul hf.cont))
  have h₂ : IntegrableOn (fun r => first v d χ h y r * (halfJac d y r * (h*deriv f r))) (window d) :=
    win_int ((hb.right _ hy).cont.mul (hj.mul (continuousOn_const.mul hf.slope)))
  have h₃ : IntegrableOn (fun r => shape v d χ h y r * halfJac d y r * f r) (window d) :=
    win_int (((shape_cont hv hc).continuousOn.mul hj).mul hf.cont)
  have h₄ := hi.add ((Integrable.sub h₁ h₂).const_mul h)
  have h₅ := h₃.const_mul (alpha v d y+l)
  refine Eq.trans (setIntegral_congr_fun measurableSet_Icc
    (g := fun r => deriv (flux v d χ h y f) r +
      h * (zeroth v d U χ h y r * (halfJac d y r * f r) -
        first v d χ h y r * (halfJac d y r * (h*deriv f r))) -
      (alpha v d y+l)*(shape v d χ h y r * halfJac d y r * f r))
    (fun _ hr => identity hv hd hs hc hf hr hh)) ?_
  erw [integral_sub h₄ h₅,integral_add hi ((Integrable.sub h₁ h₂).const_mul h),
    integral_const_mul,integral_const_mul,integral_sub h₁ h₂,flux_integral hv hd hs hc hf,
    ho hy,mul_zero,sub_zero,zero_add]


end Corner.RayForm
