module
public import Resonant.Mixed.Reference
public import Resonant.Mixed.Solve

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

variable {a : ι → Y → ℝ} {p : ι → Y → X B} {κ : ι → ℝ}

lemma Run.pairing (h : Path R τ false n u) (g : Path R τ b n w) :
    Path R τ b n (fun i x => pair B (u i x) (w i x)) :=
  h.bilin g (pair B) fun ha hb => pair_right ha hb

lemma Run.project (h : Path R τ false n u) :
    Path R τ false n (fun i x => proj (u i x)) := by
  apply Run.testOp (h.reg.mono fun _ hi => proj_smooth hi)
  intro f hf
  exact h.smul (h.pairing (Run.fixed hf))

lemma Run.shifted (hp : Path R τ false n p) (ha : Path R τ false n a)
    (hu : Path R τ false n u) :
    Path R τ false n (fun i x => shift (p i x) (a i x) (u i x)) := by
  refine Run.testOp ?_ ?_
  · filter_upwards [hp.reg,ha.reg,hu.reg] with i h1 h2 h3
    exact shift_smooth h1 h2 h3
  intro f hf
  have hx := ((Run.const R τ n (1:X B)).sub hp).mul (Run.fixed hf)
  have hy := (hu.smul (hu.pairing (Run.fixed hf))).smul (ha.sub (Run.const R τ n (1:ℝ)))
  exact (Run.fixed hf).sub ((hx.add hy).clm (S B))

lemma Run.green (hp : Path R τ false n p) (ha : Path R τ false n a)
    (hu : Path R τ false n u)
    (hs : FamilyLine R (fun i => p i (τ i)) (fun i => a i (τ i)) (fun i => u i (τ i)) κ) :
    Path R τ false n (fun i x => RankOne.green (p i x) (a i x) (u i x)) := by
  have ht := (hp.shifted ha hu).inverse (hs.sep.mono fun _ hi => hi.invertible) hs.inverse_cost
  refine Run.testOp ?_ ?_
  · filter_upwards [hp.reg,ha.reg,hu.reg,hs.sep] with i h1 h2 h3 h4
    exact green_smooth h4 h1 h2 h3
  intro f hf
  have hr := (Run.fixed hf).sub (hu.smul (hu.pairing (Run.fixed hf)))
  exact ht.app (hr.clm (S B))
end Corner.Mixed
