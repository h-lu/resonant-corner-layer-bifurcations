module
public import Resonant.AngularCut.Sum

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

lemma lower (H : State v S M h m γ C D f w)
    (hf : Bottom f') (hr : Rest w') :
    5 * margin S γ * Rungs.weight M h w' ≤ energy (central S M h) w' +
      cross (patch S M h) w' (f'+w') + C^2 / margin S γ * h^2 * Rungs.weight M h f' := by
  have ha := hr.reserve H.ground M h
  have hb := (abs_le.mp (H.small.diag w')).1
  have hc := hf.young H.sharp (margin_pos H.ground) w'
  have hd : cross (patch S M h) w' (f'+w') =
      cross (patch S M h) w' f' + energy (patch S M h) w' := by
    rw [GroundBand.cross,map_add,inner_add_right,Complex.add_re]; rfl
  rw [hd]
  linarith only [ha,hb,hc,neg_le_abs (cross (patch S M h) w' f'),
    abs_nonneg (cross (patch S M h) w' f'),mul_nonneg (margin_pos H.ground).le (weight_nn M h w')]

lemma tiny_norm (H : Window F) (hb : ∀ x, |F x| ≤ 1) (hd : ∀ x, |deriv F x| ≤ B)
    (hh : |h*M.ρ*B| ≤ 1) (hw : Mask F w w') :
    Real.sqrt (Rungs.weight M h w') ≤ 2 * Real.sqrt (Rungs.weight M h w) := by
  have hq : (h*M.ρ*B)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (weight_nn ..),Real.sq_sqrt (weight_nn ..)]
  exact (weight_bound H hb hd hw M h).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hq]) (weight_nn ..))

structure Gate (F : Line) (B : ℝ) : Prop extends Window F where
  one : ∀ x, |F x| ≤ 1
  pos : 0 < B
  bound : ∀ x, |deriv F x| ≤ B

lemma transfer (H : State v S M h m γ C D f w) (K : Gate F B)
    (hf' : Bottom f') (hw : Mask F w w') (hy : Mask F w' w'')
    (he : |cross (patch S M h) w'' (f+w) - cross (patch S M h) w' (f'+w')| ≤ δ) :
    5 * margin S γ * Rungs.weight M h w' ≤
      C^2 / margin S γ * h^2 * Rungs.weight M h f' + h^3 +
      (h*M.ρ)^2 * ‖act (deriv F) (J S.A w)‖^2 + δ := by
  have hl := lower H hf' (hw.rest K.toWindow H.rest)
  have hp := K.toWindow
  have hv : ‖J S.A w''‖ ≤ 1 := by
    have ht := H.mass
    have he' : ‖J S.A w‖ ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      unfold Rayleigh.mass at ht
      linarith only [ht,sq_nonneg ‖J S.A f‖]
    exact (sq_bound hp K.one hy).trans ((sq_bound hp K.one hw).trans he')
  have ht := ((le_abs_self _).trans (H.quasi.test w'')).trans
    (mul_le_mul_of_nonneg_right hv (pow_nonneg H.hpos.le 3))
  rw [formula hp H.ground H.bottom H.rest hw hy] at ht
  linarith only [hl,ht,(abs_le.mp he).1,sq_nonneg ((h*m) * ‖J S.A w'‖)]

end Corner.AngularCut
