module
public import Resonant.WindowSum.Fatou

@[expose] public noncomputable section
namespace Corner.WindowSum
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {Y : Cylinder} {L : Levels} {ψ : Traveling}
    {N k n m j i M : ℕ} {a b c r s t C A B H p θ ε δ ρ η h x y D : ℝ}
    {d : Data N} {U : Family N} {f : Field N} {σ : Bool}
open Centers MeanWindow SingularPatch
open scoped ENNReal
open WindowGap
variable {ι X : Type} {I : Set ℝ} {V : ι → Set ℝ} {R : ℝ} {z : ℕ → ℕ → ℝ}

def label (Y : Cylinder) (x y R : ℝ) : Key :=
  (floorIndex (R*Y.ρ) x, floorIndex R y)

def radius (x y : ℝ) := Real.sqrt (x^2+y^2)

def ratioAt (v : Normal) (x y : ℝ) := Real.sqrt v.a / radius x y

structure Spot (v : Normal) (Y : Cylinder) (x y : ℝ) : Prop where
  rho : 0 < Y.ρ
  x_pos : 0 < x
  y_nonneg : 0 ≤ y
  mode : Y.toroidal = true ∨ y = 0
  range : ratioAt v x y ∈ Ioo 1 2

lemma radial (hx : 0 < x) : 0 < radius x y := by unfold radius; positivity

lemma scaled_index {a : ℝ → ℝ} (hx : 0 ≤ x)
    (ha : Tendsto a (𝓝[>] 0) (𝓝[>] 0)) :
    Tendsto (fun R => a R * floorIndex (a R) x) (𝓝[>] 0) (𝓝 x) := by
  have hl : Tendsto (fun R => x - a R) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub (ha.mono_right nhdsWithin_le_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [ha.eventually self_mem_nhdsWithin] with R hR
    linarith only [(lies hR hx).2]
  filter_upwards [ha.eventually self_mem_nhdsWithin] with R hR
  exact (lies hR hx).1

lemma goes_up {a : ℝ → ℝ} (hx : 0 < x)
    (ha : Tendsto a (𝓝[>] 0) (𝓝[>] 0)) :
    Tendsto (fun R => floorIndex (a R) x) (𝓝[>] 0) atTop := by
  unfold floorIndex
  simp_rw [div_eq_mul_inv]
  exact tendsto_nat_floor_atTop.comp (ha.inv_tendsto_nhdsGT_zero.const_mul_atTop hx)

lemma shrink (hρ : 0 < Y.ρ) :
    Tendsto (fun R => R*Y.ρ) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using Azimuth.small.mul_const Y.ρ,
    eventually_mem_nhdsWithin.mono fun _ h => mul_pos h hρ⟩

namespace Spot
variable (P : Spot v Y x y)
include P

lemma first : Tendsto (fun R => (label Y x y R).1) (𝓝[>] (0:ℝ)) atTop :=
  goes_up P.x_pos (shrink P.rho)

lemma momentum :
    Tendsto (fun R => R*Y.ρ*(label Y x y R).1) (𝓝[>] (0:ℝ)) (𝓝 x) :=
  scaled_index P.x_pos.le (shrink P.rho)

lemma frequency : Tendsto (fun R => R*normFreq Y.ρ (label Y x y R).1 (label Y x y R).2)
    (𝓝[>] (0:ℝ)) (𝓝 (radius x y)) := by
  have hb : Tendsto (fun R => R*(label Y x y R).2) (𝓝[>] (0:ℝ)) (𝓝 y) :=
    scaled_index P.y_nonneg tendsto_id
  apply (((P.momentum.pow 2).add (hb.pow 2)).sqrt).congr'
  filter_upwards [eventually_mem_nhdsWithin] with R hR
  change 0 < R at hR
  unfold normFreq
  rw [← Real.sqrt_sq hR.le,← Real.sqrt_mul (sq_nonneg R)]
  congr 1
  simp only [Real.sqrt_sq hR.le]
  ring

lemma allowed (R : ℝ) : admissible Y (label Y x y R).2 := by
  rcases P.mode with h|h
  · exact .inl h
  simp [admissible,label,h,floorIndex]

end Spot

end Corner.WindowSum
