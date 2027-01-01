module
public import Resonant.GraphBounds.Bilinear

@[expose] public noncomputable section
namespace Corner.GraphBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}


lemma iterate_add (s : List Letter) (T U : Words.Pairing) :
    iterate s (fun g f => T g f + U g f) = fun g f => iterate s T g f + iterate s U g f := by
  induction s generalizing T U with
  | nil => rfl
  | cons d s ih =>
    have he : comm d (fun g f => T g f + U g f) =
        fun g f => comm d T g f + comm d U g f := by
      funext g f
      simp only [Words.comm]
      ring
    rw [iterate,he,ih,iterate,iterate]

lemma iterate_mul (s : List Letter) (α : ℂ) (T : Words.Pairing) :
    iterate s (fun g f => α * T g f) = fun g f => α * iterate s T g f := by
  induction s generalizing T with
  | nil => rfl
  | cons d s ih =>
    have he : comm d (fun g f => α * T g f) =
        fun g f => α * comm d T g f := by
      funext g f
      simp only [Words.comm,mul_add]
    rw [iterate,he,ih,iterate]

lemma iterate_sub (s : List Letter) (T U : Words.Pairing) :
    iterate s (fun g f => T g f - U g f) = fun g f => iterate s T g f - iterate s U g f := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    (iterate_add s T (fun g f => -1 * U g f)).trans
      (congrArg (fun A : Words.Pairing => fun g f => iterate s T g f + A g f)
        (iterate_mul s (-1) U))

lemma Regular.add (hA : Regular R S A) (hD : Regular R S D) :
    Regular R S (fun i g f => A i g f + D i g f) := by
  intro s
  simp only [iterate_add]
  exact (hA s).add (hD s)

lemma Regular.mul (hA : Regular R S A) (hχ : Cost R false χ) :
    Regular R S (fun i g f => χ i * A i g f) := by
  intro s
  simp only [iterate_mul]
  exact (hA s).mul hχ

lemma Regular.sub (hA : Regular R S A) (hD : Regular R S D) :
    Regular R S (fun i g f => A i g f - D i g f) := by
  intro s
  simp only [iterate_sub]
  exact (hA s).sub (hD s)

lemma Regular.zero (R : Regime ι) (S : Scale) :
    Regular R S (fun _ _ _ => 0) := by
  have he (s : List Letter) : iterate s (fun _ _ => 0) = fun _ _ => 0 := by
    induction s with
    | nil => rfl
    | cons d s ih =>
      rw [iterate,show comm d (fun _ _ => 0) = (fun _ _ => 0) by funext g f; simp [Words.comm],ih]
  intro s
  simp only [he]
  exact ⟨_,Variation.Growth.const (a := 0) le_rfl,Eventually.of_forall fun _ _ _ _ _ => by simp⟩

lemma Regular.sum {κ : Type} (Z : Finset κ) {Y : κ → ι → Words.Pairing}
    (hY : ∀ j ∈ Z, Regular R S (Y j)) :
    Regular R S (fun i g f => ∑ j ∈ Z, Y j i g f) := by
  induction Z using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Regular.zero R S
  | @insert j Z hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hY j (Finset.mem_insert_self ..)).add
      (ih fun k hk => hY k (Finset.mem_insert_of_mem hk))


end Corner.GraphBounds
