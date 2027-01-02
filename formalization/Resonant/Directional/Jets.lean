module
public import Resonant.Directional.Transform

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away RankOne
variable {ι X Y Z W : Type} [TopologicalSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {R : Regime ι} {D : ι → Set X} {τ : X → ℝ} {n k : ℕ}
  {f g : ι → ℝ → X → ℝ → Y} {u : ι → ℝ → X → ℝ → Z}


def obs (τ : X → ℝ) (f : ι → ℝ → X → ℝ → Y) := fun i a x => f i a x (τ x)
def dt (f : ι → ℝ → X → ℝ → Y) := fun i a x => deriv (f i a x)

structure Jets (R : Regime ι) (D : ι → Set X) (τ : X → ℝ) (n : ℕ)
    (f : ι → ℝ → X → ℝ → Y) : Prop where
  reg : ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ x ∈ D i, ContDiffAt ℝ ∞ (f i a x) (τ x)
  each : ∀ k ≤ n, One R D (fun i a x => iteratedDeriv k (f i a x) (τ x))

namespace Jets
lemma base (h : Jets R D τ n f) : One R D (obs τ f) := by
  simpa only [iteratedDeriv_zero] using! h.each 0 (Nat.zero_le _)

lemma down (h : Jets R D τ (n+1) f) : Jets R D τ n f :=
  ⟨h.reg,fun k hk => h.each k (Nat.le_succ_of_le hk)⟩

lemma next (h : Jets R D τ (n+1) f) : Jets R D τ n (dt f) := by
  refine ⟨?_,fun k hk => ?_⟩
  · filter_upwards [h.reg] with i hi
    filter_upwards [hi] with a ha x hx
    exact ((ha _ hx).fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  · simpa only [dt,iteratedDeriv_succ'] using h.each (k+1) (by omega)

lemma build (h : Jets R D τ n f) (hd : Jets R D τ n (dt f)) : Jets R D τ (n+1) f := by
  refine ⟨h.reg,fun k hk => ?_⟩
  cases k with
  | zero => exact h.each 0 (Nat.zero_le _)
  | succ k => simpa only [dt,iteratedDeriv_succ'] using hd.each k (by omega)

lemma zero (hr : ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ x ∈ D i, ContDiffAt ℝ ∞ (f i a x) (τ x))
    (h : One R D (obs τ f)) : Jets R D τ 0 f := by
  refine ⟨hr,fun k hk => ?_⟩
  obtain rfl := Nat.eq_zero_of_le_zero hk
  simpa only [iteratedDeriv_zero] using! h

lemma congr (h : Jets R D τ n f)
    (he : ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ x ∈ D i, g i a x =ᶠ[𝓝 (τ x)] f i a x) :
    Jets R D τ n g := by
  refine ⟨?_,fun k hk => (h.each k hk).congr ?_⟩
  · filter_upwards [h.reg,he] with i hi hh
    filter_upwards [hi,hh] with a ha he x hx
    exact (ha x hx).congr_of_eventuallyEq (he x hx)
  · filter_upwards [he] with i hi
    filter_upwards [hi] with a ha
    intro x hx
    exact (ha x hx).iteratedDeriv_eq k

lemma fixed {v : ι → ℝ → X → Y} (h : One R D v) (τ : X → ℝ) (n : ℕ) :
    Jets R D τ n (fun i a x _ => v i a x) := by
  induction n generalizing v with
  | zero =>
    exact zero (Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ => contDiffAt_const) h
  | succ n ih =>
    apply (ih h).build
    unfold dt
    simp only [deriv_const']
    exact ih (One.static h.compact (Eventually.of_forall fun _ => continuousOn_const) (Cost.zero _ _))

lemma const (hs : ∀ᶠ i in R.l, IsCompact (D i)) (τ : X → ℝ) (n : ℕ) (y : Y) :
    Jets R D τ n (fun _ _ _ _ => y) :=
  fixed (One.static hs (Eventually.of_forall fun _ => continuousOn_const) (Cost.const _ y)) _ _

end Jets
end Corner.Directional
