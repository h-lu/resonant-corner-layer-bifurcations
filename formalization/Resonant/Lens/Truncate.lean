module
public import Resonant.Lens.Layers

@[expose] public noncomputable section
namespace Corner.Lens
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Gauge OuterPath
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}


def partialSum (u : Piece N) (W : ℕ → Piece N) (k : ℕ) : Piece N :=
  fun a D h x => trunc k (u a D h x) (fun i => W i a D h x)

def highSum (u : Piece N) (W : ℕ → Piece N) (k : ℕ) : Piece N :=
  fun a D h x => RefBuild.top k (u a D h x) (fun i => W i a D h x)

def scaleH : Piece N := fun _ _ h _ => h

namespace Cost
lemma times (hf : Cost b L A f) (hg : Cost b L B g) {C : ℝ} (hc : C ≤ A+B) :
    Cost b L C (f*g) := (hf.mul hg).lower hc

lemma pointwise {I : Finset κ} {F : κ → Piece N} (h : ∀ j ∈ I, Cost b L A (F j)) :
    Cost b L A (fun a D h x => ∑ j ∈ I, F j a D h x) :=
  (sum h).congr fun _ => .of_forall fun _ => by simp [Probe.read,Finset.sum_apply]

lemma pow (hf : Cost b L A f) (k : ℕ) :
    Cost b L (A*k) (fun a D h x => f a D h x ^ k) := by
  induction k with
  | zero => simp only [Nat.cast_zero,mul_zero,pow_zero]; exact const 1 _ _
  | succ k ih =>
    simp only [pow_succ]
    exact ih.times hf (by push_cast; linarith)

variable {W : ℕ → Piece N}

lemma truncation (hu : Cost b L A u) (ha : 0 ≤ A) (hw : ∀ i, Cost b L B (W i)) (k : ℕ) :
    Cost b L B (partialSum u W k) := by
  refine pointwise (I := Finset.range (k+1))
    (F := fun i a D h x => u a D h x ^ i * W i a D h x) fun i _ => ?_
  exact (hu.pow i).times (hw _) (le_add_of_nonneg_left (by positivity))

lemma higher (hu : Cost b L A u) (ha : 0 ≤ A) (hw : ∀ i, Cost b L B (W i)) (k : ℕ) :
    Cost b L (B+B) (highSum u W k) := by
  let T (i j : ℕ) (a : Site N) (D : Set (E N)) (h : ℝ) (x : E N) :=
    if k < i+j then u a D h x ^ (i+j-(k+1)) * W i a D h x * W j a D h x else 0
  refine pointwise (I := Finset.range (k+1)) (F := fun i a D h x =>
    ∑ j ∈ Finset.range (k+1), T i j a D h x) fun i _ => ?_
  refine pointwise (F := T i) fun j _ => ?_
  unfold T
  split_ifs
  · exact ((hu.pow _).times (hw i) (le_add_of_nonneg_left (by positivity))).mul (hw j)
  exact zero _ _ _

lemma stepDiff (hu : Cost b L A u) (h : Cost b L B (W (k+1))) :
    Cost b L (A*((k:ℝ)+2)+B) (u*partialSum u W (k+1) - u*partialSum u W k) := by
  have hd := (hu.pow (k+2)).mul h
  rw [Nat.cast_add,Nat.cast_ofNat] at hd
  refine hd.congr fun _ => .of_forall fun _ => ?_
  simp only [Probe.read,partialSum,trunc,Pi.mul_apply,Pi.sub_apply,Finset.sum_range_succ _ (k+1),
    pow_succ _ (k+1)]
  ring

end Cost

end Corner.Lens
