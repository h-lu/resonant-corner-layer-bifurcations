module
public import Resonant.SpinSource.Waves

@[expose] public noncomputable section
namespace Corner.SpinSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
open Strip (Plane)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor across inside band)
open SpinMoment (lag)
open ShapeStrip (Block)
open SlowSource (rhs partner)
open PoleSource (Pair Sources formula at_zero profile_bound gate_bound gate_off envelope controlled
  restore unit_of_frame)
open ShapeFrame (waves)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
  {P : Revolution} {G : Block v P} {x y z s : ℝ} {f g u w : Wave}

lemma mixed (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (a : ℂ) :
    ‖α*a + star β * star a‖ ≤ 2*‖a‖ := by
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,norm_star,norm_star,two_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hα)
    (mul_le_of_le_one_left (norm_nonneg _) hβ)

lemma mix (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    (hf : ∀ z a, Pair (u z a) (w z a) δ B) (z a : ℝ) :
    Pair (twoWave u α β z a) (twoWave w α β z a) δ (2*B) := by
  have ht := hf z a
  refine ⟨(mixed hα hβ _).trans (by gcongr; exact ht.left),
    (mixed hα hβ _).trans (by gcongr; exact ht.right),?_⟩
  rw [twoWave,twoWave,add_sub_add_comm,← mul_sub,← mul_sub,← star_sub,mul_assoc 2]
  exact (mixed hα hβ _).trans (by gcongr; exact ht.diff)

structure Bounded (u : Wave) : Prop where
  rapid : rapidWave u
  norm : waveNorm u ≤ 2

lemma two (hu : PoleSource.Unit u) (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) :
    Bounded (twoWave u α β) := by
  have he := Quartic.two hu.rapid α β
  refine ⟨he,?_⟩
  have ht := Carrier.monotone_norm (c := 2) he hu.rapid (fun z a => mixed hα hβ _)
  rwa [hu.norm,mul_one] at ht

lemma Bounded.partner_le (hu : Bounded u) (τ : Bool) : waveNorm (partner τ u) ≤ 2 := by
  cases τ
  · exact (CubicDecay.wave_star u).le.trans hu.norm
  exact hu.norm

end Corner.SpinSource
