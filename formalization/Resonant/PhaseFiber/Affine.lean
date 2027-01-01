module
public import Resonant.PhaseSection.Reduction

@[expose] public noncomputable section
namespace Corner.PhaseFiber
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open NearZero
variable {θ α : E m} {v y₀ : E n} {Y : E m → E n → E n}
    {P : E m → E n → E k} {γ : E m → E n} {L : E n →L[ℝ] E n}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalGraph
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : E m × E n → ℝ} {U : E m × E n → E k} {W : E k → E k}
variable {R : ℝ} {M : E n →L[ℝ] E n}

structure Family (k m n : ℕ) where
  center : E m → E k
  inc : E m → E n →L[ℝ] E k
  proj : E m → E k →L[ℝ] E n
  iso : ∀ θ v, ‖inc θ v‖ = ‖v‖
  dual : ∀ θ x v, ⟪proj θ x,v⟫ = ⟪x,inc θ v⟫
  sc : ContDiff ℝ ∞ center
  si : ContDiff ℝ ∞ (fun p : E m × E n => inc p.1 p.2)
  sp : ContDiff ℝ ∞ (fun p : E m × E k => proj p.1 p.2)
  pc : ∀ i, Function.Periodic center (EuclideanSpace.single i period)
  pi : ∀ i, Function.Periodic inc (EuclideanSpace.single i period)
  pp : ∀ i, Function.Periodic proj (EuclideanSpace.single i period)

namespace Family
variable (D : Family k m n)

lemma shrink (θ : E m) (x : E k) : ‖D.proj θ x‖ ≤ ‖x‖ := by
  by_cases h : D.proj θ x = 0
  · simp [h]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  rw [← sq,← real_inner_self_eq_norm_sq,D.dual]
  exact (real_inner_le_norm _ _).trans (by rw [D.iso])

def point (θ : E m) (v : E n) := D.center θ + D.inc θ v
def field (F : E k → E k) (θ : E m) (v : E n) := D.proj θ (F (D.point θ v))

lemma origin (θ : E m) : D.point θ 0 = D.center θ := by simp [point]

lemma dist (θ : E m) (v : E n) : dist (D.point θ v) (D.center θ) = ‖v‖ := by
  simp [point,dist_eq_norm,D.iso]

lemma bound (θ : E m) (v : E n) : ‖D.point θ v‖ ≤ ‖D.center θ‖ + ‖v‖ :=
  (norm_add_le _ _).trans (by rw [D.iso])

lemma smooth : ContDiff ℝ ∞ (Function.uncurry D.point) :=
  (D.sc.comp contDiff_fst).add D.si

lemma period_point (i : Fin m) :
    Function.Periodic D.point (EuclideanSpace.single i period) := by
  intro θ
  funext v
  simp only [point,D.pc i θ,D.pi i θ]

lemma period_field (F : E k → E k) (i : Fin m) :
    Function.Periodic (D.field F) (EuclideanSpace.single i period) := by
  intro θ
  funext v
  simp only [field,D.period_point i θ,D.pp i θ]

lemma derivative (θ : E m) (v : E n) : HasFDerivAt (D.point θ) (D.inc θ) v :=
  (D.inc θ).hasFDerivAt.const_add (D.center θ)

lemma regular (h : ContDiffAt ℝ ∞ F (D.point θ v)) :
    ContDiffAt ℝ ∞ (Function.uncurry (D.field F)) (θ,v) :=
  D.sp.contDiffAt.comp (θ,v) (contDiffAt_fst.prodMk (h.comp (θ,v) D.smooth.contDiffAt))

lemma df (h : ContDiffAt ℝ ∞ F (D.point θ v)) (y : E n) :
    fderiv ℝ (D.field F θ) v y =
      D.proj θ (fderiv ℝ F (D.point θ v) (D.inc θ y)) := by
  have he := (D.proj θ).hasFDerivAt.comp v
    ((h.differentiableAt (by simp)).hasFDerivAt.comp v (D.derivative θ v))
  exact DFunLike.congr_fun he.fderiv y

end Family

end Corner.PhaseFiber
