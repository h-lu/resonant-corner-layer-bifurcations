module
public import Resonant.ShapeOrder.Powers

@[expose] public noncomputable section
namespace Corner.ShapeOrder
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundForm
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {m₁ m₂ : ℕ} {κ : Bool} {e : ℝ}
variable {F G H J : Family}

/-- The first order term has parity opposite to the sign of the tested slots. -/
structure Pure (K : Set ℝ) (e : ℝ) (F : Family) : Prop where
  first : Rated K false 1 F
  cancel : Rated K false 2 (F + const e * reverse F)

namespace Pure

lemma congr (hf : Pure K e F) (he : Agree K F G) : Pure K e G := by
  refine ⟨hf.first.congr he,hf.cancel.congr ?_⟩
  filter_upwards [he,(mirror K).eventually he] with y ha hb
  filter_upwards [ha,hb] with q ha hb
  simp only [Pi.add_apply,Pi.mul_apply,reverse,ha,hb]

lemma eq (hf : Pure K e F) (he : ∀ q p, F q p = G q p) : Pure K e G :=
  hf.congr (Eventually.of_forall fun _ => Eventually.of_forall fun _ => he ..)

lemma high (hf : Rated K false 2 F) (e : ℝ) : Pure K e F :=
  ⟨hf.lower (by decide),hf.add ((Rated.constant K false e).mul hf.reverse)⟩

lemma add (hf : Pure K e F) (hg : Pure K e G) : Pure K e (F+G) := by
  refine ⟨hf.first.add hg.first,(hf.cancel.add hg.cancel).eq ?_⟩
  intro q p
  simp only [Pi.add_apply,Pi.mul_apply,reverse]
  ring

lemma neg (hf : Pure K e F) : Pure K e (-F) := by
  refine ⟨hf.first.neg,hf.cancel.neg.eq ?_⟩
  intro q p
  simp only [Pi.add_apply,Pi.mul_apply,Pi.neg_apply,reverse]
  ring

lemma sub (hf : Pure K e F) (hg : Pure K e G) : Pure K e (F-G) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma exact_odd (hf : Rated K false 1 F)
    (he : ∀ᶠ y in tests K, ∀ᶠ q in 𝓝 y.1, F q y.2 + e * F q (flip y.2) = 0) :
    Pure K e F :=
  ⟨hf,rated_from_zero he false 2⟩

lemma mul (hf : Pure K e F) (hg : Rated K false 0 G)
    (he : Rated K false 1 (G - reverse G)) : Pure K e (F*G) := by
  refine ⟨hf.first.mul hg,((hf.cancel.mul hg.reverse).add (hf.first.mul he)).eq ?_⟩
  intro q p
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,reverse]
  ring

lemma mul_even (hf : Pure K e F) (hg : Rated K false 0 G)
    (he : ∀ q p, G q (flip p) = G q p) : Pure K e (F*G) := by
  apply hf.mul hg
  apply (Rated.zero K false 1).eq
  intro q p
  simp [reverse,he]

end Pure

end Corner.ShapeOrder
