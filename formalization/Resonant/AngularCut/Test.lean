module
public import Resonant.AngularCut.Support

@[expose] public noncomputable section
namespace Corner.AngularCut
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}
open GroundSlice
open SmallEnergy
variable {u' w' w'' f' : graph S.A} {R : Strip.Field}

def size (M : Cylinder) (h : ℝ) (u : graph S.A) := Real.sqrt (Rungs.weight M h u)

lemma size_nn (M : Cylinder) (h : ℝ) (u : graph S.A) : 0 ≤ size M h u := Real.sqrt_nonneg _

lemma pairing_size (M : Cylinder) (h : ℝ) (u w : graph S.A) :
    |(⟪J S.A u,J S.A w⟫_ℂ).re| ≤ size M h u * size M h w :=
  (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans
    (mul_le_mul (norm_value M h u) (norm_value M h w) (norm_nonneg _) (Real.sqrt_nonneg _)))

def test (d d₁ : ℝ → ℂ) :=
  (∫ x in (0:ℝ)..period, star (deriv (deriv d) x) * d₁ x).re

lemma cross_estimate (H : State v S M h m γ C D f w)
    (hg : Bottom g) (hf : Bottom f') (w' : graph S.A) :
    |cross (patch S M h) g (f'+w')| ≤
      C * h^2 * size M h g * size M h f' + C * h * size M h g * size M h w' := by
  have he := hf.cross_bound hg H.sharp
  have ha := hg.mixed H.sharp w'
  rw [cross_eq H.sharp.symm w' g] at ha
  rw [mul_right_comm _ (Real.sqrt (Rungs.weight M h f'))] at he
  rw [GroundBand.cross,map_add,inner_add_right,Complex.add_re]
  exact (abs_add_le ..).trans (add_le_add he ha)

lemma test_raw (H : State v S M h m γ C D f w) (K : AngularCut.Window F)
    (hf : Rep (J S.A f) (pureWave S d₁)) (hd : Circular d) (ha : Fixed F d)
    (hg : Rep (J S.A g) (pureWave S d))
    (hu : Mask F f f') (hw : Mask F w w') :
    (h*M.ρ)^2 * |test d d₁| ≤ h^2 * size M h g * ((C+D) * size M h f' + h) +
      C*h*size M h g*size M h w' := by
  have hr := H.quasi.test g
  have he := GroundSlice.weak H.ground H.rest hf hd hg M h m
  rw [← patch_pair K hd hg ha (hu.add hw) H.valid,← pairing K hd hg ha hu] at he
  change _ = _ - _ - (h*M.ρ)^2 * test d d₁ at he
  have h₁ := cross_estimate H (bottom hg)
    (bottom (show Rep (J S.A f') (pureWave S (complexify F*d₁)) by rw [hu.val]; exact K.pure hf)) w'
  have h₂ := mul_le_mul H.detune (pairing_size M h g f') (abs_nonneg _)
    (mul_nonneg H.size.le (sq_nonneg h))
  rw [← abs_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (show ‖J S.A g‖ ≤ size M h g from norm_value M h g)
    (pow_nonneg H.hpos.le 3)
  rw [← abs_of_nonneg (sq_nonneg (h*M.ρ)),← abs_mul,abs_le]
  constructor <;> linarith only [abs_le.mp hr,he,abs_le.mp h₁,abs_le.mp h₂,h₃]

end Corner.AngularCut
