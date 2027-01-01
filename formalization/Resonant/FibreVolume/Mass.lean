module
public import Resonant.FibreVolume.Polar

@[expose] public noncomputable section
namespace Corner.FibreVolume
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}
open Rotation (ray dir)
variable {g : E (k+1+j) ≃ₗᵢ[ℝ] E (k+1+j)}
    {U Y : Family (k+1+j)} {u u' : Field (k+1+j)}
    {A : Data n} {f l : Field n} {a₀ b₀ : E n} {F : Set (E (k+1+j))}
open Rotation (big small pack)
variable {N : ℕ} {H : Field N} {δ : Data N} {b₁ : Field (k+1)} {b₂ : Field (k+1+j)}
open Physical Outside
open FibreGauge (gain embed)

lemma volume_int (hd : Geometry δ) (hH : ContinuousOn H δ.closed) :
    Integrable (δ.Ω.indicator H) :=
  (integrable_indicator_iff hd.isOpen.measurableSet).mpr
    ((hH.integrableOn_compact hd.compact).mono_set subset_closure)

lemma mass (hd : Geometry d) (hp : HalfSpace d) (ha : Geometry (rotated d j r))
    (hc : ContinuousOn p d.closed)
    (he : ∀ x ∈ (rotated d j r).Ω, b₂ x =
      gain j (quotient (k+1) j x)^2 * p (quotient (k+1) j x)) :
    (∫ x in (rotated d j r).Ω, b₂ x) = area j * ∫ a in d.Ω, p a := by
  let f := fun a => gain j a ^ 2 * p a
  have h₁ : (rotated d j r).Ω.indicator b₂ = d.Ω.indicator f ∘ quotient (k+1) j := by
    funext x
    by_cases h : quotient (k+1) j x ∈ d.Ω
    · have ha' : x ∈ (rotated d j r).Ω := h
      rw [Function.comp_apply,indicator_of_mem ha',indicator_of_mem h,he x ha']
    have ha' : x ∉ (rotated d j r).Ω := h
    rw [Function.comp_apply,indicator_of_notMem ha',indicator_of_notMem h]
  have h₂ : (fun a => tau a ^ j * d.Ω.indicator f a) = d.Ω.indicator p := by
    funext a
    by_cases h : a ∈ d.Ω
    · rw [indicator_of_mem h,indicator_of_mem h]
      dsimp only [f]
      rw [← mul_assoc,mul_comm (tau a ^ j),FibreGauge.square j (hp a (subset_closure h)),one_mul]
    rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]
  have hf : ContinuousOn f d.closed := fun a h =>
    (((FibreGauge.gain_smooth j (hp a h)).continuousAt.pow 2).continuousWithinAt.mul (hc a h))
  have hq : MapsTo (quotient (k+1) j) (rotated d j r).closed d.closed := by
    rw [Rotation.closed hp]; exact mapsTo_preimage ..
  have hi : Integrable (d.Ω.indicator f ∘ quotient (k+1) j) := by
    change Integrable ((rotated d j r).Ω.indicator (f ∘ quotient (k+1) j))
    exact volume_int ha (hf.comp (Rotation.continuous k j).continuousOn hq)
  have hz (a) (ht : tau a ≤ 0) : d.Ω.indicator f a = 0 :=
    indicator_of_notMem (fun h => ht.not_gt (hp a (subset_closure h))) _
  rw [← integral_indicator ha.isOpen.measurableSet,h₁,← integral_indicator hd.isOpen.measurableSet,
    ← h₂]
  exact polar hz hi (h₂.symm ▸ volume_int hd hc)

def norming (k j : ℕ) (h : ℝ) := density (k+1) h / area j

lemma paired (hd : Geometry d) (hp : HalfSpace d) (ha : Geometry (rotated d j r))
    (hb : Smooth d.closed b₁) (hb' : ∀ x ∈ d.closed, 0 < b₁ x)
    (hc : ContinuousOn p d.closed) (hc' : ContinuousOn q d.closed) (h : ℝ) :
    weighted (rotated d j r) (b₁ ∘ quotient (k+1) j) (norming k j) h (embed j p) (embed j q) =
      weighted d b₁ (density (k+1)) h p q := by
  let f : Field (k+1) := fun a => norming k j h / b₁ a^2 * p a * q a
  have hf : ContinuousOn f d.closed := fun a hx =>
    ((continuousWithinAt_const.div ((hb a hx).continuousAt.continuousWithinAt.pow 2)
      (pow_ne_zero 2 (hb' a hx).ne')).mul (hc a hx)).mul (hc' a hx)
  unfold weighted
  rw [mass hd hp ha hf,← integral_const_mul]
  · apply integral_congr_ae
    filter_upwards with a
    dsimp only [f,norming]
    have ht := positive j
    field_simp
  intro x _
  simp only [f,embed,Function.comp_apply]
  ring

lemma quadratic (j : ℕ) (β p : Field (k+1)) :
    ((β ∘ quotient (k+1) j)^2 * embed j p^2) =
    embed j (fun a => β a^2 * gain j a * p a^2) := by
  funext x
  simp only [Pi.mul_apply,Pi.pow_apply,embed,Function.comp_apply]
  ring

end Corner.FibreVolume
