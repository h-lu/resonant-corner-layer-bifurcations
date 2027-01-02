module
public import Resonant.Means.Jets
public import Resonant.Mixed.Windows

@[expose] public noncomputable section
namespace Corner.Common
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Crossing Away Isolate RankOne
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N} {D : Set (E N)} {U V : Family N}
  {v : Normal} {p u w : Field N} {i j k n M : ℕ} {a b c h r s t L A C θ K T β ε : ℝ}
  {ι κ : Type} {R : Regime ι} {H : ℕ → ℝ} {I : ℕ → ℕ} {σ : ι → ℝ} {flat : Bool}


/-- Pointwise data over the fixed Neumann domain. -/
structure Stage (B : Base N) where
  p : Field N
  smooth : Smooth B.d.closed p
  ref : Family N
  j : ℕ

namespace Stage
variable (z₀ : Stage B)
def base : Base N := ⟨B.d.mean z₀.p,Means.mean_geometry B.ok z₀.smooth⟩
def val (h : ℝ) := level z₀.base z₀.ref z₀.j h
def pot (h : ℝ) : X B := potential z₀.base z₀.ref h
def freq (h : ℝ) := reduced z₀.base z₀.ref z₀.j h
def vec (h : ℝ) : X B := vector z₀.base z₀.ref z₀.j h
def error (h : ℝ) : X B := err z₀.base z₀.ref h
def inverse (h : ℝ) : Operator B := RankOne.op z₀.base z₀.ref z₀.j h
def refValue (h : ℝ) : X B := LogBounds.ref z₀.base z₀.ref h
def mean : X B := Folds.mean z₀.base

lemma shared_resolver : Folds.S z₀.base = Folds.S B := by rfl
lemma shared_pair : pair z₀.base = pair B := by rfl

lemma line {u : X B} (he : IsolatedLine (B := z₀.base) (z₀.pot h) (z₀.freq h) u a) :
    IsolatedLine (B := B) (z₀.pot h) (z₀.freq h) u a := by
  obtain ⟨⟨hf,hn,ht⟩,ha,hb⟩ := he
  refine ⟨⟨?_,hn,?_⟩,ha,?_⟩
  · unfold Fixed at hf ⊢
    rw [shared_resolver] at hf
    exact hf
  · unfold Fixed at ht ⊢
    rw [shared_resolver] at ht
    exact ht
  unfold Forced at hb ⊢
  rw [shared_resolver] at hb
  exact hb

lemma inverse_eq (h : ℝ) :
    z₀.inverse h = (h^2)⁻¹ • green (z₀.pot h) (z₀.freq h) (z₀.vec h) := by
  unfold inverse RankOne.op RankOne.right RankOne.green RankOne.shift
  rw [shared_resolver]
  rfl

end Stage

end Corner.Common
