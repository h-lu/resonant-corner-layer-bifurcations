module
public import Resonant.RankOne.Radii
public import Resonant.Isolate.Orient
public import Resonant.Away.Reference

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


def err (B : Base N) (U : Family N) (h : ℝ) := Away.trace B (residual B.d U h)
def op (B : Base N) (U : Family N) (i : ℕ) (h : ℝ) :=
  right h (potential B U h) (level B U i h) (vector B U i h)

lemma err_eq (hr : ResidualFlat B.d U) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Realizes B (residual B.d U h) (err B U h) :=
  (Zoom.residual_flat hr).1.mono fun _ hi => trace_eq B (hi trivial).1

lemma err_cost (hr : ResidualFlat B.d U) (R : Regime ι) :
    Cost R true (fun i => err B U (R.h i)) :=
  (residual_jets R hr (R.down.eventually (err_eq hr)) 0).value

def radius (h a : ℝ) := h^2/(3*a/4)

lemma radius_cost (ht : Tendsto τ R.l (𝓝 0)) (L : ℝ) :
    Cost R false (fun i => radius (timeH (R.h i) (τ i)) (R.h i ^ L)) := by
  have hu := from_move ht (Cost.pow (move ht) 2)
  refine ((hu.mul (inv_power R L)).mul (Cost.const R (4/3:ℝ))).congr ?_
  apply Eventually.of_forall
  intro i
  simp only [radius,move,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

structure Scope (B : Base N) (U : Family N) (R : Regime ι) (τ : ι → ℝ)
    (I : ι → ℕ) (L A₀ : ℝ) : Prop where
  time : Tendsto τ R.l (𝓝 0)
  reg : SmoothN B.d U
  weights : Weights B.d U
  flat : ResidualFlat B.d U
  frames : ∀ᶠ i in R.l, Frame B U (timeH (R.h i) (τ i)) (I i) (R.h i ^ L) (R.h i ^ A₀)

def point (R : Regime ι) (τ : ι → ℝ) (i : ι) := timeH (R.h i) (τ i)

namespace Scope
variable (hs : Scope B U R τ I L A₀)
include hs

lemma line : FamilyLine R (fun i => potential B U (point R τ i))
    (fun i => Crossing.reduced B U (I i) (point R τ i))
    (fun i => vector B U (I i) (point R τ i))
    (fun i => radius (point R τ i) (R.h i ^ L)) := by
  obtain ⟨ε,he,hg⟩ := interval B hs.reg
  refine ⟨hs.frames.mono fun _ hf => at_margin hf.margin hf.unit.fixed hf.unit.norm,
    from_move hs.time (pot_cost hg he hs.weights _),?_,radius_cost hs.time L⟩
  have hh : Cost R false (fun i => level B U (I i) (point R τ i)) := by
    refine Cost.of_le (Rate.power R L) ?_
    filter_upwards [hs.frames] with i hi
    exact hi.margin.center.le.trans (by linarith [hi.margin.pos])
  simp only [Crossing.reduced,div_eq_mul_inv]
  exact hh.mul (from_move hs.time (inv_sq _))

lemma op_cost : Cost R false (fun i => op B U (I i) (point R τ i)) :=
  hs.line.green_cost.smul (from_move hs.time (inv_sq _))

lemma scale : ∀ᶠ D : ℝ in atTop, Size R D (fun i => op B U (I i) (point R τ i))
    (fun i => vector B U (I i) (point R τ i)) (fun i => err B U (point R τ i)) :=
  choose_size hs.op_cost hs.line.vec (from_move hs.time (err_cost hs.flat _))

end Scope

end Corner.RankOne
