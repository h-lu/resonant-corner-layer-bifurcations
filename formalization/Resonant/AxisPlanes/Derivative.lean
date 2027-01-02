module
public import Resonant.AxisPlanes.Split

@[expose] public noncomputable section
namespace Corner.AxisPlanes
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open PairAxes CircleFrame PhaseFiber
variable {D E₀ : PairAxes.Two} {U₀ : Axes k m n}
    {θ φ : E 1} {v w₀ : E 3} {ξ η : E 4} {u₁ u₂ : E 2} {R : ℝ}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def model (D : PairAxes.Two) (B C s : ℝ) := DilateField.base (PairCubic.field D B C) s

lemma model_smooth (D : PairAxes.Two) (B C s : ℝ) : ContDiff ℝ ∞ (model D B C s) :=
  (scalar 4 s).contDiff.add (PairCubic.regular _ _ _)

lemma value (D : PairAxes.Two) (B C s : ℝ) (x : E 4) :
    D.fst (model D B C s x) =
    (s+PairCubic.amp B C (D.fst x) (D.snd x)) • D.fst x := by
  rw [model,DilateField.base,PairCubic.field,map_add,map_smul,D.left,add_smul]

lemma other (D : PairAxes.Two) (B C s : ℝ) (x : E 4) :
    D.snd (model D B C s x) =
    (s+PairCubic.amp B C (D.snd x) (D.fst x)) • D.snd x :=
  value (flip D) B C s x

lemma derivative (D : PairAxes.Two) (B C s : ℝ) (x y : E 4) :
    D.fst (fderiv ℝ (model D B C s) x y) =
    (s+PairCubic.amp B C (D.fst x) (D.snd x)) • D.fst y +
    (B*⟪D.fst x,D.fst y⟫ + C*⟪D.snd x,D.snd y⟫) • D.fst x := by
  have h₁ := (hasStrictFDerivAt_norm_sq (D.fst x)).hasFDerivAt.comp x D.fst.hasFDerivAt
  have h₂ := (hasStrictFDerivAt_norm_sq (D.snd x)).hasFDerivAt.comp x D.snd.hasFDerivAt
  have h := ((((h₁.const_mul B).add (h₂.const_mul C)).mul_const (2:ℝ)⁻¹).const_add s).smul D.fst.hasFDerivAt
  have he := D.fst.hasFDerivAt.comp x ((model_smooth D B C s).differentiable (by simp) x).hasFDerivAt
  have hh : D.fst ∘ model D B C s = fun x =>
      (s+PairCubic.amp B C (D.fst x) (D.snd x)) • D.fst x := funext (value D B C s)
  rw [hh] at he
  simp only [PairCubic.amp,div_eq_mul_inv] at he
  have ht := DFunLike.congr_fun (he.unique h) y
  rw [ContinuousLinearMap.comp_apply] at ht
  rw [ht]
  simp [PairCubic.amp,div_eq_mul_inv]
  congr 2 <;> ring

lemma derivative_other (D : PairAxes.Two) (B C s : ℝ) (x y : E 4) :
    D.snd (fderiv ℝ (model D B C s) x y) =
    (s+PairCubic.amp B C (D.snd x) (D.fst x)) • D.snd y +
    (B*⟪D.snd x,D.snd y⟫ + C*⟪D.fst x,D.fst y⟫) • D.snd x :=
  derivative (flip D) B C s x y

end Corner.AxisPlanes
