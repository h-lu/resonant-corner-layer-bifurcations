module
public import Resonant.RadialCost.Potential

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

def radial (d : Data N) (U : Family N) (h l : ℝ) (y : E N) (u : Field N) :=
  ∫ t in window d, form d U h l y (trace d y u) (trace d y u) t

lemma kernel_mass (hd : Geometry d) (hy : y ∈ d.surface) (v : Normal) (χ : Line) (h : ℝ) :
    mass d y (kernel v d χ h y) = amount v d χ h y := by
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  rw [kernel,div_pow,half_sq hd hy hr,mul_div_cancel₀ _ (jac_pos hd hy hr).ne']

lemma diagonal_l (hv : Calibrated v) (hu : Counting.Lower d U c C h)
    (hy : y ∈ d.surface) (hc : Cut χ d.r₀) (l : ℝ) :
    (∫ r in window d, form d U h l y (kernel v d χ h y) (kernel v d χ h y) r) =
      diagonal v d U χ h y - l * amount v d χ h y := by
  have hf := kernel_local hv hu.geom hy hc h
  rw [diagonal,RayForm.diagonal hu hy hf l,RayForm.diagonal hu hy hf 0,
    kernel_mass hu.geom hy,zero_mul,sub_zero]

lemma projected (hv : Calibrated v) (hl : Label d D) (hu : Counting.Lower d U c C h)
    (T : Collar d) (hy : y ∈ d.surface) (hc : Cut χ d.r₀)
    (hψ : ClassicalField d ψ) (l : ℝ) :
    radial d U h l y (Compression.project T D v χ h ψ) =
      (diagonal v d U χ h y - l * amount v d χ h y) * scalar v d D χ h ψ y ^ 2 := by
  have he := factor (U := U) (l := l) hv hu.geom T hl hy hc hu.pos hψ
  rw [radial,he]
  have hs (g f : Line) : form d U h l y g f = form d U h l y f g :=
    funext fun t => by unfold form; ring
  rw [hs (kernel v d χ h y),he,diagonal_l hv hu hy hc]
  ring

lemma trial_energy (hv : Calibrated v) (hl : Label d D) (hu : Counting.Lower d U c C h)
    (T : Collar d) (hy : y ∈ D) (hc : Cut χ d.r₀) (hp : Surface.C2 D p) (l : ℝ) :
    radial d U h l y (trial v T D χ h p) =
      (diagonal v d U χ h y - l * amount v d χ h y) * p y ^ 2 := by
  have hs := hl.1 hy
  have hf := trace_local hu.geom hs (TangentCost.classical hv hu.geom T hl hc hp h)
  have hk := kernel_local hv hu.geom hs hc h
  have hg : Local d (fun r => kernel v d χ h y r * p y) :=
    fun _ hr => (hk _ hr).mul contDiffAt_const
  have he : EqOn (trace d y (trial v T D χ h p)) (fun r => kernel v d χ h y r * p y)
      (window d) := fun _ hr => lift_at T hl hy hr
  rw [← diagonal_l hv hu hs hc,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp only [form,derivative_eq hu.geom hf hg he ht,he ht,
    (((hk t ht).differentiableAt one_ne_zero).hasDerivAt.mul_const (p y)).deriv]
  ring

lemma quadratic (hu : Counting.Lower d U c C h) (hy : y ∈ d.surface)
    (hf : Local d f) (hg : Local d g) (l : ℝ) :
    (∫ t in window d, form d U h l y (f+g) (f+g) t) =
      (∫ t in window d, form d U h l y g g t) +
      (∫ t in window d, form d U h l y f f t) +
      2 * (∫ t in window d, form d U h l y g f t) := by
  erw [← integral_const_mul,← integral_add (form_int hu hy hg hg l) (form_int hu hy hf hf l),
    ← integral_add ((form_int hu hy hg hg l).add (form_int hu hy hf hf l))
      ((form_int hu hy hg hf l).const_mul 2)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp only [Pi.add_apply,form,deriv_add ((hf t ht).differentiableAt one_ne_zero)
    ((hg t ht).differentiableAt one_ne_zero)]
  ring

end Corner.RadialCost
