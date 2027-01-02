module
public import Resonant.RayForm.Projection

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
lemma young {x p q : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : x^2 ≤ p*q) :
    -(δ*q + p/(4*δ)) ≤ x := by
  rcases hq.eq_or_lt with he|he
  · rw [← he,mul_zero] at hx ⊢
    have hz := le_antisymm hx (sq_nonneg x)
    rw [sq_eq_zero_iff.mp hz]
    exact neg_nonpos.mpr (by positivity)
  have ht : 0 ≤ 4*δ*(δ*q+x) + p := by
    apply nonneg_of_mul_nonneg_right _ he
    linarith only [sq_nonneg (2*δ*q+x),hx]
  have he' := (neg_le_iff_add_nonneg).mpr (show 0 ≤ x + (δ*q + p/(4*δ)) by
    field_simp
    linarith)
  linarith

lemma diagonal (hu : Counting.Lower d U c C h) (hy : y ∈ d.surface) (hf : Local d f) (l : ℝ) :
    (∫ t in window d, form d U h l y f f t) =
      energy d h y f + potentialEnergy d U h y f - l * mass d y f := by
  have hi := energy_int hf y h
  have hj := potential_int hu hy hf
  have hk := (mass_int hf y).const_mul l
  rw [energy,potentialEnergy,mass,← integral_const_mul,← integral_add hi hj]
  erw [← integral_sub (Integrable.add hi hj) hk]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ => by
    simp only [form,Pi.add_apply]
    ring

lemma split (hu : Counting.Lower d U c C h) (hy : y ∈ d.surface) (hf : Local d f)
    (hg : Local d g) (he : w = f + g) (l : ℝ) :
    (∫ t in window d, form d U h l y w f t) =
      (∫ t in window d, form d U h l y f f t) + ∫ t in window d, form d U h l y g f t := by
  rw [← integral_add (form_int hu hy hf hf l) (form_int hu hy hg hf l),he]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp only [form,Pi.add_apply,deriv_add ((hf t ht).differentiableAt one_ne_zero)
    ((hg t ht).differentiableAt one_ne_zero)]
  ring



lemma radial_lower (hv : Calibrated v) (T : Collar d) (hl : Label d D)
    (hu : Counting.Lower d U c C h) (hy : y ∈ d.surface) (hc : Cut χ d.r₀)
    (hψ : ClassicalField d ψ) (ha : 1/2 ≤ amount v d χ h y) (hb : Bounds v d D U χ K h)
    (hg : Coercive v d D U χ δ h) (hδ : 0 < δ) (he : l ≤ δ) :
    let f := trace d y (rest T D v χ h ψ)
    δ/2*(energy d h y f + mass d y f) - (2*K/δ)*h^2 * mass d y (trace d y ψ) ≤
      ∫ t in window d, form d U h l y (trace d y ψ) f t := by
  have hd := hu.geom
  have hh := hu.pos
  let f := trace d y (rest T D v χ h ψ)
  have hf : Local d f := trace_local hd hy (rest_reg hv hd T hl hc hh hψ)
  have hp := trace_local hd hy (project_reg hv hd T hl hc hh hψ)
  have ho : Orth v d D χ h y f := rest_orth hv hd T hl hc hh hψ y
  have h₁ := hg y hy f hf ho l he
  have h₂ := cross_bound hv hd T hl hy hc hh hψ ha hb hf ho l
  have h₃ := mass_nonneg hd hy (trace d y ψ)
  have h₄ := hb.pos
  have hk := young (show 0 < δ/2 by positivity) (by positivity)
    (add_nonneg (energy_nonneg hd hy h f) (mass_nonneg hd hy f)) h₂
  have hs : trace d y ψ = f + trace d y (Compression.project T D v χ h ψ) :=
    funext fun t => by simp [f,trace,rest]
  have hc' := split hu hy hf hp hs l
  rw [diagonal hu hy hf] at hc'
  rw [show 4*K*h^2*mass d y (trace d y ψ)/(4*(δ/2)) =
    2*K/δ*h^2*mass d y (trace d y ψ) by field_simp] at hk
  change _ ≤ ∫ t in window d, form d U h l y (trace d y ψ) f t
  rw [hc']
  dsimp only [f] at h₁ hk ⊢
  linarith only [h₁,hk]

def Radial (v : Normal) (T : Collar d) (D : Set (E N)) (U : Family N)
    (χ : Line) (δ K h : ℝ) :=
  ∀ y ∈ d.surface, ∀ ψ, ClassicalField d ψ → ∀ l ≤ δ,
    let f := trace d y (rest T D v χ h ψ)
    δ * (energy d h y f + mass d y f) - K*h^2 * mass d y (trace d y ψ) ≤
      ∫ t in window d, form d U h l y (trace d y ψ) f t

theorem radial (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hu : Reference v d D U) (hc : Cutoff χ d.r₀ a) :
    ∃ δ > 0, ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Radial v T D U χ δ K h := by
  obtain ⟨δ,hδ,hg⟩ := coercivity hv hd hl hu hc
  obtain ⟨K,hK,hb⟩ := bounds hv hd hl hu hc
  obtain ⟨c,_,C,_,hz⟩ := Counting.lower hd hu.1 hu.2.2.1
  refine ⟨δ/2,by positivity,2*K/δ,by positivity,?_⟩
  filter_upwards [hg,hb,hz,uniform_amount hv hd hc] with h hg hb hz ha y hy ψ hψ l he
  exact radial_lower hv T hl hz hy hc.cut hψ (ha _ hy) hb hg hδ (by linarith)


end Corner.RayForm
