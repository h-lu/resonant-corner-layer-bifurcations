module
public import Resonant.SpinMoment.Moment

@[expose] public noncomputable section
namespace Corner.SpinMoment
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian Strip
open ModeCut (normE normE_sq)
open ModeProduct (solve moment)
open PoleSource (Pair Sources)
open PoleForm (Coercive cost cost_pos Difference)
open PoleInverse (Solution)
open Quartic (Gap Allowed)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {S : Scale} {u w : graph S.A} {f g : Wave} {Q : Op S}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
open SlowSource (rhs partner)
open PoleGap (degree)
open SpinCenter (Values)
variable {ξ ζ : Wave}

structure Stable (S : Scale) (v : Normal) (M : Cylinder) (m : ℕ) (h t δ A B : ℝ) : Prop where
  data : S.L.potential = v.lower
  scale : h ≤ 1 ∧ t ≤ 1 ∧ h^2 ≤ 2*t^2
  costs : 0 < A ∧ 0 < B
  left : Allowed v M h m
  right : Allowed v M t m
  lower : Coercive S M h
  upper : Coercive S M t
  form : ∀ τ, Difference M h (operator S M t (degree τ m) - operator S M h (degree τ m)) δ B

lemma Stable.value (H : Stable S v M m h t δ A B) (τ : Bool)
    (hf : Sources (rhs τ M h ξ) (rhs τ M t ζ) δ A) :
    h^16 * |moment v M t (degree τ m) (rhs τ M t ζ) -
      moment v M h (degree τ m) (rhs τ M h ξ)| ≤ loss S A B * |δ| := by
  apply difference H.data H.left.calibration H.left.valid H.right.valid H.scale.1 H.scale.2.1
    H.scale.2.2 H.costs.1 H.costs.2 H.lower H.upper _ _ hf (H.form τ)
  · cases τ
    · exact H.left.zero
    exact H.left.twice
  cases τ
  · exact H.right.zero
  exact H.right.twice

lemma read_value (H : Allowed v M h m) (hf : rapidWave ξ) (he : RealQuartic v M h m ξ a) :
    a = ModeProduct.self v M h m ξ := by
  obtain ⟨hk,hw⟩ := Quartic.sources H.valid hf
  exact (H.real hf).unique he
    ⟨_,_,ModeProduct.paired H.calibration H.valid H.zero hk,
      ModeProduct.paired H.calibration H.valid H.twice hw,rfl⟩

lemma Stable.quartic (H : Stable S v M m h t δ A B)
    (hf : ∀ τ, Sources (rhs τ M h ξ) (rhs τ M t ζ) δ A)
    (hξ : rapidWave ξ) (hζ : rapidWave ζ)
    (ha : RealQuartic v M h m ξ a) (hb : RealQuartic v M t m ζ b) :
    h^16 * |a-b| ≤ 6*loss S A B * |δ| := by
  have hu := H.value false (hf _)
  have hw := H.value true (hf _)
  simp only [rhs,degree, Bool.false_eq_true,↓reduceIte] at hu hw
  rw [read_value H.left hξ ha,read_value H.right hζ hb,ModeProduct.self,ModeProduct.self,
    ← abs_of_nonneg (by positivity : 0 ≤ h^16),← abs_mul,abs_le]
  rw [← abs_of_nonneg (by positivity : 0 ≤ h^16),← abs_mul,abs_le] at hu hw
  constructor <;> linarith

end Corner.SpinMoment
