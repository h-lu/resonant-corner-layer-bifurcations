module
public import Resonant.SupWave.Point

@[expose] public noncomputable section
namespace Corner.SupWave
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}
open Orbit


lemma moment_norm (f : Wave) (z x : ℝ) : ‖gen .phase f z x‖ = |z| * ‖f z x‖ := by
  simp only [gen,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,along,id_eq,
    norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

lemma weighted (j : ℕ) : ∃ K, Majorant K ∧
    ∀ ⦃f : Wave⦄, rapidWave f → ∀ z x, (1+|z|)^j * ‖f z x‖ ≤ K f := by
  induction j with
  | zero => simpa only [pow_zero,one_mul] using valuation
  | succ j ih =>
    obtain ⟨K,hk,he⟩ := ih
    refine ⟨_,hk.add (hk.pre .phase),fun f hf z x => ?_⟩
    have ht := add_le_add (he hf z x) (he (gen_rapid .phase hf) z x)
    rw [moment_norm] at ht
    exact (show _ = _ by rw [pow_succ]; ring).trans_le ht


end Corner.SupWave
