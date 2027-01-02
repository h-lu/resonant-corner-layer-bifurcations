module
public import Resonant.Recurrence.Root

@[expose] public noncomputable section
namespace Corner.Response
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Folds Away Isolate RankOne
open scoped RealInnerProductSpace
variable {N : ℕ} {B : Base N} {σ : Bool} {ι : Type} {R : Regime ι} {w ξ : X B}
  {a b c : ℝ}


structure Point (B : Base N) where
  T : Operator B
  v : X B
  E : X B
  P : X B
  g : X B
  b : ℝ
  δ : ℝ

namespace Point
variable (p : Point B)

def q := p.δ • p.g
def mass := moment p.v
def effect := pair B p.v (p.P * p.g)
def x (w : X B) := pair B p.v w
def y (w : X B) := w-p.q
def main (w : X B) := p.x w • p.v
def rest (w : X B) := p.y w - p.main w
def energy (w : X B) := p.mass * (p.x w)^2 + p.δ * |p.effect|
def scale (w : X B) := (p.energy w)⁻¹

def equation (σ : Bool) (w : X B) := Recurrence.Root σ p.T p.v p.E p.P p.q p.b w

def null (w ξ : X B) := ‖ξ‖ = 1 ∧
    ξ - p.main ξ = -p.T ((2:ℝ) • (p.y w*ξ)) ∧
    p.b*p.x ξ + pair B p.v ((2:ℝ) • (p.y w*ξ)) = 0

def quadratic (w : X B) := p.y w ^ 2 - p.main w ^ 2
def mixed (w ξ : X B) := p.y w * ξ - p.main w * p.main ξ

structure Signs (σ : Bool) : Prop where
  mass_pos : 0 < p.mass
  delta_pos : 0 < p.δ
  direction : if σ then 0 < p.effect else p.effect < 0

variable {p} (hs : p.Signs σ)
include hs

lemma Signs.ne : p.effect ≠ 0 := by
  have h := hs.direction
  split at h
  · exact h.ne'
  exact h.ne

lemma Signs.positive (w : X B) : 0 < p.energy w :=
  add_pos_of_nonneg_of_pos (mul_nonneg hs.mass_pos.le (sq_nonneg _))
    (mul_pos hs.delta_pos (abs_pos.mpr hs.ne))

lemma Signs.x_scale (w : X B) : ‖p.scale w * (p.x w)^2‖ ≤ ‖p.mass⁻¹‖ := by
  have hp := hs.positive w
  have hm := hs.mass_pos
  rw [scale,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    ← div_eq_inv_mul,← one_div,div_le_div_iff₀ hp hm,one_mul,mul_comm]
  exact le_add_of_nonneg_right (mul_nonneg hs.delta_pos.le (abs_nonneg _))

lemma Signs.delta_scale (w : X B) : ‖p.scale w * p.δ‖ ≤ ‖p.effect⁻¹‖ := by
  have hp := hs.positive w
  have hδ := hs.delta_pos
  rw [scale,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs,abs_inv,← div_eq_inv_mul,
    ← one_div,div_le_div_iff₀ hp (abs_pos.mpr hs.ne),one_mul]
  exact le_add_of_nonneg_left (mul_nonneg hs.mass_pos.le (sq_nonneg _))

end Point

structure Rates (R : Regime ι) (σ : Bool) (F : ι → Point B) : Prop where
  signs : ∀ᶠ i in R.l, (F i).Signs σ
  vector : Cost R false (fun i => (F i).v)
  inverse : Cost R false (fun i => (F i).T)
  profile : Cost R false (fun i => (F i).P)
  direction : Cost R false (fun i => (F i).g)
  mass : Cost R false (fun i => (F i).mass⁻¹)
  effect : Cost R false (fun i => (F i).effect⁻¹)
  delta : Cost R true (fun i => (F i).δ)
  residual : Cost R true (fun i => (F i).δ⁻¹ • (F i).E)
  center : σ = false → Cost R true (fun i => (F i).δ⁻¹ * (F i).b)

end Corner.Response
