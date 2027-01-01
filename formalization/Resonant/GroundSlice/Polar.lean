module
public import Resonant.GroundSlice.Bounds

@[expose] public noncomputable section
namespace Corner.GroundSlice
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

lemma polar (ht : Symmetric T) (t : ℝ) (f g : graph S.A) :
    energy T (f + (t:ℂ) • g) =
      energy T f + t^2*energy T g + 2*t*cross T g f := by
  rw [expand ht]
  simp only [energy,GroundBand.cross,map_smul,inner_scale_left,inner_scale_right,
    Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

lemma diagonal_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : ∀ t : ℝ, 2*t*x ≤ c*(a+t^2*b)) :
    |x| ≤ c*Real.sqrt a*Real.sqrt b := by
  have ht : discrim (-(c*b)) (2*x) (-(c*a)) ≤ 0 :=
    discrim_le_zero_of_nonpos fun t => by linarith only [he t]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
  unfold discrim at ht
  linarith only [ht]

lemma Bottom.cross_bound (hf : Bottom f) (hg : Bottom g) (H : Compressed M h T C) :
    |cross T g f| ≤ C*h^2 * Real.sqrt (Rungs.weight M h f) * Real.sqrt (Rungs.weight M h g) := by
  apply diagonal_bound (weight_nn ..) (weight_nn ..) (mul_nonneg H.pos.le (sq_nonneg h))
  intro t
  let D := plus S (central S M h) S.d
  have he : Symmetric D := symm_plus (symmetric_central S M h) _
  have hw (w : graph S.A) : Rungs.weight M h w = energy D w := (energy_add _ _ _).symm
  have hu (s : ℝ) := abs_le.mp ((hf.add (hg.scale (s:ℂ))).compressed H)
  have ht := (hu t).2
  have hs := (hu (-t)).1
  rw [hw,polar H.symm,polar he] at ht hs
  rw [hw,hw]
  linarith only [ht,hs]

end Corner.GroundSlice
