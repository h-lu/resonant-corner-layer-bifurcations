module
public import Resonant.Control.Index

@[expose] public noncomputable section
namespace Corner.Control
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F G : Controls → X} {A : Controls → X →L[ℝ] Y} {U : Controls → Y}
  {a b c C K L h : ℝ} {H : ℕ → ℝ} {n i : ℕ}
  {f g : ℕ → Controls → X} {u : ℕ → Controls → Y} {T : ℕ → Controls → X →L[ℝ] Y}

def Vanishing (f : ℕ → Controls → X) :=
  ∀ ε > (0:ℝ), ∀ᶠ i in atTop, Bound (f i) ε

lemma Rate.power (hh : Down H) (a : ℝ) :
    Rate H (fun i _ => H i ^ a) a := by
  refine Rate.const one_pos ?_
  exact Eventually.of_forall fun i => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hh.1 i).le _),one_mul]

lemma Rate.vanish (h : Rate H f a) (hh : Down H) (ha : 0 < a) : Vanishing f :=
  fun _ hε => h.small hh ha hε

namespace Vanishing

lemma congr (hf : Vanishing f)
    (he : ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ t in 𝓝 (0:ℝ), g i (move r u t) = f i (move r u t)) :
    Vanishing g :=
  fun _ hε => ((hf _ hε).and he).mono fun _ hi => hi.1.congr hi.2

lemma add (hf : Vanishing f) (hg : Vanishing g) : Vanishing (fun i r => f i r + g i r) := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε),hg _ (half_pos hε)] with i hi hj
  simpa only [add_halves] using hi.add hj

lemma sub (hf : Vanishing f) (hg : Vanishing g) : Vanishing (fun i r => f i r - g i r) := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε),hg _ (half_pos hε)] with i hi hj
  simpa only [add_halves] using hi.sub hj

lemma mul {f g : ℕ → Controls → ℝ} (hf : Vanishing f) (hg : Rate H g 0) :
    Vanishing (fun i r => f i r * g i r) := by
  intro ε hε
  obtain ⟨K,hK,h⟩ := hg
  filter_upwards [hf (ε/(2*K)) (by positivity),h] with i hi hk
  rw [Real.rpow_zero,mul_one] at hk
  have he := (hi.map (ContinuousLinearMap.mul ℝ ℝ)).app hk
  refine he.mono ?_
  have hl : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  calc
    _ ≤ 2 * (1 * (ε / (2 * K)) * K) := by gcongr
    _ = ε := by field_simp

lemma mul_sub {f g : ℕ → Controls → ℝ}
    (hf : Vanishing (fun i r => f i r - a)) (hg : Vanishing (fun i r => g i r - b))
    (hr : Rate H g 0) : Vanishing (fun i r => f i r * g i r - a*b) := by
  refine ((hf.mul hr).add (hg.mul (Rate.fixed H a))).congr ?_
  exact Eventually.of_forall fun i r u _ _ => Eventually.of_forall fun t => by ring

lemma real {f : ℕ → Controls → ℝ} (hf : Vanishing f) (ha : 0 < a) :
    ∀ᶠ i in atTop, SquareBound (f i) a := (hf a ha).mono fun _ hi => Bound.real.mp hi

end Vanishing


end Corner.Control
