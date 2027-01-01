module
public import Resonant.Mixed.Closed
public import Resonant.Mixed.Chart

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

variable {ν : Type} {S' : Regime ν} {π : ν → ι}

lemma pull_jets {a : ι → X B} (h : Jets R b n a) (ht : Tendsto π S'.l R.l)
    (he : ∀ i, S'.h i = R.h (π i)) : Jets S' b n (a ∘ π) := by
  induction n generalizing a with
  | zero => exact RankOne.pull (σ := π) (R := R) (S := S') h.value ht he
  | succ n ih =>
    obtain ⟨hu,g,hg,hj⟩ := h
    exact ⟨RankOne.pull (σ := π) (R := R) (S := S') hu ht he,fun j => g j ∘ π,ht.eventually hg,fun j => ih (hj j)⟩

lemma Run.pull_time {a : ι → ℝ → X B} (h : Fields R σ b n k a)
    (ht : Tendsto π S'.l R.l) (he : ∀ i, S'.h i = R.h (π i)) :
    Fields S' (σ ∘ π) b n k (a ∘ π) :=
  via_levels (ht.eventually h.reg) fun j hj => pull_jets (h.level j hj) ht he

lemma FrameBounds.pull (h : FrameBounds B U R σ I L A₀)
    (ht : Tendsto π S'.l R.l) (he : ∀ i, S'.h i = R.h (π i)) :
    FrameBounds B U S' (σ ∘ π) (I ∘ π) L A₀ := by
  refine ⟨⟨h.time.comp ht,h.reg,h.weights,h.flat,?_⟩,?_,?_,?_⟩
  · simpa only [Function.comp_apply,he] using ht.eventually h.frames
  · simpa only [Function.comp_apply,point,he] using ht.eventually h.near
  · simpa only [Function.comp_apply,point,he] using ht.eventually h.stable
  intro n k
  have he' : timePot B U S' = timePot B U R ∘ π := by
    funext i y
    simp only [timePot,he,Function.comp_apply]
  rw [he']
  exact (h.pot n k).pull_time ht he

lemma Run.fst [Law R P] {x : ι → W} (h : Run R τ P n f) :
    Run R (fun i => (τ i,x i)) P n (fun i z => f i z.1) :=
  Run.pre (σ := fun i => (τ i,x i)) (ContinuousLinearMap.fst ℝ Y W) h

end Corner.Mixed
