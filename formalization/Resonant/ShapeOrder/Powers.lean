module
public import Resonant.ShapeOrder.Rate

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

open ShapeSpeed

lemma path_step (σ : Bool) (q : Plane) :
    HasDerivAt (fun t => (path σ q t).2) (if σ then q.2 else 0) 0 := by
  cases σ
  · exact hasDerivAt_const _ _
  simpa only [Real.exp_zero,mul_one] using! (Real.hasDerivAt_exp 0).const_mul q.2

lemma step_size (K : Set ℝ) : Size K 1 step := by
  refine ⟨0,1,one_pos,?_⟩
  filter_upwards [pos K] with y hh
  simp [step,abs_of_pos hh,height]

lemma rated_step (K : Set ℝ) (κ : Bool) : Rated K κ 1 step := by
  have hs : Along K κ 1 step := Along.build (step_size K) (Size.zero K 1)
    fun _ => Eventually.of_forall fun y => hasDerivAt_const _ y.1.2
  apply Rated.build hs
  rintro (_|_)
  · exact ⟨_,Along.zero K κ 1,Eventually.of_forall fun y => path_step false y.1⟩
  exact ⟨_,hs,Eventually.of_forall fun y => path_step true y.1⟩

lemma normal_size (K : Set ℝ) : Size K 0 normal := by
  refine ⟨1,1,one_pos,Eventually.of_forall fun y => ?_⟩
  simp [normal,height]

lemma rated_normal (K : Set ℝ) (κ : Bool) : Rated K κ 0 normal := by
  have hs : Along K κ 0 normal := Along.build (normal_size K) (Size.zero K 0)
    fun _ => Eventually.of_forall fun y => hasDerivAt_const _ y.2.1
  exact Rated.build hs fun _ => ⟨_,Along.zero K κ 0,Eventually.of_forall fun y =>
    hasDerivAt_const _ y.2.1⟩

lemma Rated.power (hf : Rated K κ n F) (k : ℕ) : Rated K κ (n*k) (F^k) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,pow_zero]
    exact Rated.constant K κ 1
  | succ k ih =>
    rw [Nat.mul_succ,pow_succ]
    exact ih.mul hf

lemma rated_weight (K : Set ℝ) (κ : Bool) (i : Axis) :
    Rated K κ 0 (fun q _ => FlatForm.wt q.2 i) := by
  fin_cases i
  · exact Rated.constant K κ 1
  · exact Rated.constant K κ 1
  exact (rated_step K κ).lower (Nat.zero_le _)

lemma rated_from_zero (hf : ∀ᶠ y in tests K, ∀ᶠ q in 𝓝 y.1, F q y.2 = 0) (κ : Bool) (n : ℕ) :
    Rated K κ n F :=
  (Rated.zero K κ n).congr (hf.mono fun _ h => h.mono fun _ he => he.symm)

lemma Rated.eq (hf : Rated K κ n F) (he : ∀ q p, F q p = G q p) : Rated K κ n G :=
  hf.congr (Eventually.of_forall fun _ => Eventually.of_forall fun _ => he ..)

end Corner.ShapeOrder
