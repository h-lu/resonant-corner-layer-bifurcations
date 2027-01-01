module
public import Resonant.Mixed.Green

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

variable {p e : ℝ → X B} {a : Line} {t r : ℝ}

lemma motion (hs : IsolatedLine (p t) (a t) (e t) r)
    (he : ∀ᶠ z in 𝓝 t, Fixed (p z) (a z) (e z) ∧ pair B (e z) (e z) = 1)
    (hp : DifferentiableAt ℝ p t) (ha : DifferentiableAt ℝ a t)
    (hv : DifferentiableAt ℝ e t) :
    deriv a t = pair B (e t) (deriv p t * e t) ∧
    deriv e t - a t • green (p t) (a t) (e t) (deriv e t) =
      green (p t) (a t) (e t) (-(deriv p t * e t)) := by
  have hz : (fun z => pair B (e z) (e z) - 1) =ᶠ[𝓝 t] fun _ => 0 :=
    he.mono fun _ h => sub_eq_zero.mpr h.2
  have hn : pair B (e t) (deriv e t) = 0 := by
    have h := (deriv_pair hv.hasDerivAt).unique
      ((hasDerivAt_const t 0).congr_of_eventuallyEq hz)
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  have hf : (fun z => S B ((1-p z)*e z + a z • e z)) =ᶠ[𝓝 t] e := he.mono fun _ h => h.1
  have ht := (S B).hasFDerivAt.comp_hasDerivAt t
    (((hp.hasDerivAt.const_sub 1).mul hv.hasDerivAt).add (ha.hasDerivAt.smul hv.hasDerivAt))
  have h' := ht.unique (hv.hasDerivAt.congr_of_eventuallyEq hf)
  have hw : Forced (p t) (deriv e t)
      (-(deriv p t * e t) + deriv a t • e t + a t • deriv e t) := by
    unfold Forced
    refine Eq.trans (congrArg (S B) ?_) h'
    rw [neg_mul]
    abel
  have h := forced_inner hs.mode.fixed hw
  rw [map_add,map_add,map_neg,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hs.mode.unit,hn] at h
  have hb : deriv a t = pair B (e t) (deriv p t * e t) := by linarith
  refine ⟨hb,sub_eq_iff_eq_add.mpr ?_⟩
  have heq := forced_sub_proj hs.mode.fixed hw
  -- The complement drops the eigenvalue derivative and retains the normalization.
  rw [remove_eq hn,map_add,map_add,map_smul,map_smul,remove_eq hn,
    show remove (e t) (e t) = 0 by rw [remove_apply,hs.mode.unit,one_smul,sub_self],
    smul_zero,add_zero] at heq
  have hw' : Forced (p t) (deriv e t) (remove (e t) (-(deriv p t * e t) + a t • deriv e t)) := by
    rw [map_add,map_smul,remove_eq hn]
    exact heq
  exact (hs.unique hn hw').trans (by rw [map_add,map_smul])

end Corner.Mixed
