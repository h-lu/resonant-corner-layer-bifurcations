module
public import Resonant.BlockSpeed.Scalar

@[expose] public noncomputable section
namespace Corner.BlockSpeed
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
open LogBounds (ref)
variable {F₀ : ι → Frame B k} {M₀ : ι → MatrixR k} {l : ι → Cluster.Levels k}
  {d : ℝ}

open CenterMotion
variable {M' : ℕ} {θ H T' J' L' P A' : ℝ}
    {ν₀ : Normal} {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling}
    {P₃ : Feet N 1} {e₁ : ι → Fin k → Packet 1} {n₁ m₁ : ι → ℕ}
open LayerMatch
variable {tor : Bool} {o j l' : ℕ} {J₀ : E k →L[ℝ] E k}
    {E₀ : E k → ℝ} {F : E k → E k} {B₁ B₂ : ι → ℝ}
open RayEnergy
variable {Φ Φ' : E k → ℝ} {F' : E k → E k}
variable {G : Source ν₀ Y₀ L₁ ψ β U P₃}
open CenterRank
open LevelDrift ReverseTransfer
variable {σ : Bool}
open EndGraph SpatialJet
variable {F₁ : ι → ℝ → Frame B k} {M₁ : ι → ℝ → MatrixR k}
    {Z₁ : ι → E k → E k} {p' : ℝ}

lemma selected (C : EndGraph.Control R β U L L₀ P δ F₁ M₁ d A₁)
    (hp : P ≤ p') :
    ∀ᶠ i in (boxes R p').l,
      Cluster.Selected β U (timeH (R.h i.1) i.2) (ref B U (timeH (R.h i.1) i.2))
        (CenterRank.box (R.h i.1)) (F₁ i.1 i.2) (M₁ i.1 i.2) (δ i.1) := by
  apply boxes_iff.mpr
  filter_upwards [boxes_iff.mp C.patch.near,R.scale] with i hi hs t ht
  exact (hi t (ht.trans (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hp))).self_of_nhds

lemma short (R : Regime ι) (hp : 9 ≤ p') : Short (boxes R p') Prod.snd := by
  apply boxes_iff.mpr
  filter_upwards [R.scale] with i hi t ht
  refine ht.trans ?_
  change R.h i ^ p' ≤ R.h i ^ 9
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 (by norm_num; exact hp)

lemma centers (hc : CentersAt R Y₀ L₁ n₁ m₁ k) (p : ℝ) :
    CentersAt (boxes R p) Y₀ L₁ (n₁ ∘ Prod.fst) (m₁ ∘ Prod.fst) k :=
  (boxes_fst R p).eventually hc

lemma speed (C : EndGraph.Control R β U L L₀ P δ F₁ M₁ d A₁)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ k)
    (hp : P ≤ p') (hp' : 9 ≤ p') (hε : 0 < ε) :
    ∀ᶠ i in R.l, ∀ t, |t| ≤ R.h i ^ p' → R.h i ^ p'/2 ≤ |t| →
      ‖M₁ i t - scalar k (2*ν₀.a*t)‖ ≤ ε*|t| := by
  have he := physical_speed G (centers hc p') (short R hp') p' hε
  filter_upwards [boxes_iff.mp he,boxes_iff.mp (selected C hp),R.pos] with i hi hs hh t ht hj
  exact block hh (hs t ht) (by positivity) (hi t ht hj)

lemma common (C : EndGraph.Control R β U L L₀ P δ F₁ M₁ d A₁)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ k)
    (hp : P ≤ p') (hp' : 9 ≤ p') (K : ℝ) :
    ∀ᶠ i in R.l, ∀ t, |t| ≤ R.h i ^ p' → 0 ≤ t →
      ‖M₁ i t - scalar k (copyAt L₁ (R.h i) t (n₁ i) (m₁ i) false)‖ ≤ R.h i ^ K := by
  have he := positive G (centers hc p') (short R hp') K
  filter_upwards [boxes_iff.mp he,boxes_iff.mp (selected C hp),R.pos] with i hi hs hh t ht hj
  exact block hh (hs t ht) (by positivity) (hi t ht hj)

end Corner.BlockSpeed
