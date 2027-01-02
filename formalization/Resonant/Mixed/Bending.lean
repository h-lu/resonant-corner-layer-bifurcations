module
public import Resonant.Mixed.Drift
public import Resonant.Mixed.Erasure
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

open Corner.Germ ScalarModel

def depthCurves (B : Base N) (U : Family N) (R : Regime ι) (I : ι → ℕ)
    (K : ℝ) (g : Param (X B) → ℝ) :=
  fun i => depthValue g (parameter B U R I K i) (span B U R I K i)

lemma recover_slope (h : FrameBounds B U R σ I L A₀) (K : ℝ) :
    ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (σ i),
      span B U R I K i t * (parameter B U R I K i t).2 = eig B U R I i t := by
  filter_upwards [h.pos K,(h.width 0 K).reg] with i hi hr
  filter_upwards [hr.continuousAt.eventually_ne hi.ne'] with t ht
  exact mul_div_cancel₀ (eig B U R I i t) ht

lemma depth_flat (h : FrameBounds B U R σ I L A₀)
    (ha : Cost R true (fun i => eig B U R I i (σ i)))
    (ht : Tendsto (fun i => parameter B U R I K i (σ i)) R.l (𝓝 0))
    {g q : Param (X B) → ℝ} (hg : ContDiffAt ℝ ω g 0)
    (hq : ContDiffAt ℝ ω q 0) (he : ∀ᶠ z in 𝓝 (0:Param (X B)), g (clear z) = z.2^2*q z) :
    Initial R σ (depthCurves B U R I K g) ∧
    Bends R σ (depthCurves B U R I K g) (eig B U R I)
      (fun i t => q (parameter B U R I K i t)) := by
  have hp := h.param 2 K
  apply bending (h.eigen 2) (hp.map hq ht) ha
    (principal_error hg he hp (h.noise 2 K) (h.width 2 K) ht (recover_slope h K))
  exact (((h.width 2 K).pow 2).mul (hp.map hg ht)).reg

def measured (B : Base N) (U : Family N) (H : ℕ → ℝ) (J : ℕ → ℕ)
    (K : ℝ) (g : Param (X B) → ℝ) (j : ℕ) :=
  depthValue g (params B U (J j) (H j) (H j^K)) (spanY B U (J j) (H j) (H j^K))

variable {g : Param (X B) → ℝ}
lemma initial (hp : Prepared B U H J L A₀ c)
    (h : FrameBounds B U (regime hp.down) Prod.snd (label J) L A₀)
    (hg : Principal g) :
    ∀ᶠ K in atTop, SeqFlat H (fun j => measured B U H J K g j 0) ∧
      SeqFlat H (fun j => deriv (measured B U H J K g j) 0) := by
  obtain ⟨hg,q,hq,_,he⟩ := hg
  filter_upwards [tends_input hp.fading] with K hk
  have hi := (depth_flat (K := K) h hp.level_cost hk hg hq he).1
  exact ⟨center_flat hp.down hi.1,center_flat hp.down hi.2⟩
end Corner.Mixed
