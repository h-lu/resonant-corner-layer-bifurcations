module
public import Resonant.Mixed.Normalized

@[expose] public noncomputable section
namespace Corner.Mixed
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away
variable {ι Y Z W V : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Regime ι} {τ : ι → Y} {n m k : ℕ} {b : Bool}
    {f g : ι → Y → Z} {P : (ι → Z) → Prop} {Q : (ι → W) → Prop}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {N : ℕ} {B : Base N} {U : Family N} {D : Set (E N)} {v : Normal}
    {u w : ι → Y → X B} {σ : ι → ℝ} {I : ι → ℕ} {L A₀ ε : ℝ}
variable {H : ℕ → ℝ} {J : ℕ → ℕ} {p c K T : ℝ}

def parameter (B : Base N) (U : Family N) (R : Regime ι) (I : ι → ℕ) (K : ℝ) :=
  fun i => params B U (I i) (R.h i) (R.h i ^ K)

def span (B : Base N) (U : Family N) (R : Regime ι) (I : ι → ℕ) (K : ℝ) :=
  fun i => spanY B U (I i) (R.h i) (R.h i ^ K)

namespace FrameBounds
variable (h : FrameBounds B U R σ I L A₀)
include h

lemma inputs (n : ℕ) (K : ℝ) :
    Inputs R σ n (fun i _ => R.h i ^ K) (fun i => mass B U (I i) (R.h i))
      (eig B U R I) (rightOp B U R I) (mode B U R I) (timeErr B U R)
      (fun i t => pair B (mode B U R I i t)) :=
  ⟨Run.fixed (Cost.power R K),Run.fixed (inv_power R K),h.mass_path n,
    (h.mass_path n).inv (h.frames.mono fun _ hi => hi.oriented.2.ne') h.inverse_mass,
    h.eigen n,h.right n,(h.vec n 0).base,(flat_error h.reg h.flat h.time n 0).base,
    (h.vec n 0).base.clm (W := X B →L[ℝ] ℝ) (pair B)⟩

lemma param (n : ℕ) (K : ℝ) :
    Path R σ false n (parameter B U R I K) := (h.inputs n K).params

lemma width (n : ℕ) (K : ℝ) :
    Path R σ false n (span B U R I K) := (h.inputs n K).span

lemma inv_width (n : ℕ) (K : ℝ) :
    Path R σ false n (fun i t => (span B U R I K i t)⁻¹) := (h.inputs n K).inverse_span

lemma noise (n : ℕ) (K : ℝ) :
    Path R σ true n (fun i t => (parameter B U R I K i t).1.2) := (h.inputs n K).noise

lemma ratio (n : ℕ) (K : ℝ) :
    Path R σ false n (fun i t => (parameter B U R I K i t).2) := (h.inputs n K).linear

lemma pos (K : ℝ) : ∀ᶠ i in R.l, 0 < span B U R I K i (σ i) := by
  filter_upwards [h.frames,R.pos] with i hi hh
  exact mul_pos hi.oriented.2 (pow_pos (Real.rpow_pos_of_pos hh K) _)

end FrameBounds
end Corner.Mixed
