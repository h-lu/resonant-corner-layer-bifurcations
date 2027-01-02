module
public import Resonant.RadialCost.Projected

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

lemma lower (hv : Calibrated v) (T : Collar d) (hl : Label d D)
    (hu : Counting.Lower d U c C h) (hy : y ∈ d.surface) (hc : Cut χ d.r₀)
    (hψ : ClassicalField d ψ) (ha : 1/2 ≤ amount v d χ h y)
    (hb : RayForm.Bounds v d D U χ K h)
    (hg : Coercive v d D U χ δ h) (hδ : 0 < δ) (he : l ≤ δ) :
    (diagonal v d U χ h y - l * amount v d χ h y) * RayForm.scalar v d D χ h ψ y ^ 2 +
      δ/2 * mass d y (trace d y (rest T D v χ h ψ)) -
      (8*K/δ)*h^2 * mass d y (trace d y ψ) ≤ radial d U h l y ψ := by
  have hd := hu.geom
  have hh := hu.pos
  let f := trace d y (rest T D v χ h ψ)
  let g := trace d y (Compression.project T D v χ h ψ)
  have hf : Local d f := trace_local hd hy (rest_reg hv hd T hl hc hh hψ)
  have hp : Local d g := trace_local hd hy (project_reg hv hd T hl hc hh hψ)
  have ho : Orth v d D χ h y f := rest_orth hv hd T hl hc hh hψ y
  have h₁ := hg y hy f hf ho l he
  have h₂ := cross_bound hv hd T hl hy hc hh hψ ha hb hf ho l
  have h₃ := mass_nonneg hd hy (trace d y ψ)
  have h₄ := hb.pos
  have hk := young (show 0 < δ/4 by positivity) (by positivity)
    (add_nonneg (energy_nonneg hd hy h f) (mass_nonneg hd hy f)) h₂
  have hs : trace d y ψ = f + g := funext fun t => by simp [f,g,trace,rest]
  rw [show 4*K*h^2*mass d y (trace d y ψ)/(4*(δ/4)) =
    4*K/δ*h^2*mass d y (trace d y ψ) by field_simp] at hk
  rw [← projected hv hl hu T hy hc hψ l]
  change (∫ t in window d, form d U h l y g g t) + δ/2 * mass d y f -
    _ ≤ ∫ t in window d, form d U h l y (trace d y ψ) (trace d y ψ) t
  conv_rhs => rw [hs,quadratic hu hy hf hp,RayForm.diagonal hu hy hf]
  have hn := mul_nonneg hδ.le (energy_nonneg hd hy h f)
  unfold g
  simp only [div_eq_mul_inv] at hk h₁ ⊢
  linarith only [h₁,hk,hn]

lemma trial_mass (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hc : Cut χ d.r₀) (hp : Surface.C2 D p) (h : ℝ) :
    Pairing d (trial v T D χ h p) (trial v T D χ h p) =
      ∫ y in D, amount v d χ h y * p y ^ 2 ∂area N := by
  have hu := TangentCost.classical hv hd T hl hc hp h
  refine (pair_lift hd T hl hu (Counting.cont hu)).trans ?_
  refine setIntegral_congr_fun (Locality.label_compact hd hl).measurableSet fun y hy => ?_
  rw [← kernel_mass hd (hl.1 hy),mass,← integral_const_mul,← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  simp only [trial,lift_at T hl hy hr]
  ring

end Corner.RadialCost
