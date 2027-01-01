module
public import Resonant.SupWave.Weight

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


def place (P : Plane →L[ℝ] ℝ) : ℂ →L[ℝ] Plane →L[ℝ] ℂ :=
  ContinuousLinearMap.smulRightL ℝ Plane ℂ P

def first := place (ContinuousLinearMap.fst ℝ ℝ ℝ)
def second := place (ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma split (hf : rapidWave f) :
    fderiv ℝ (Function.uncurry f) = first ∘ Function.uncurry (dz f) +
      second ∘ Function.uncurry (dx f) := by
  funext p
  apply ContinuousLinearMap.ext
  intro q
  change fderiv ℝ (Function.uncurry f) p q = q.1 • dz f p.1 p.2 + q.2 • dx f p.1 p.2
  rw [dz_eq hf,dx_eq hf]
  have hh : q.1 • ((1,0):Plane) + q.2 • ((0,1):Plane) = q := by ext <;> simp
  have hu := congrArg (fderiv ℝ (Function.uncurry f) p) hh
  rw [map_add,map_smul,map_smul] at hu
  exact hu.symm

lemma derivative (hf : rapidWave f) (i : ℕ) (p : Plane) :
    ‖iteratedFDeriv ℝ (i+1) (Function.uncurry f) p‖ ≤
    ‖first‖ * ‖iteratedFDeriv ℝ i (Function.uncurry (dz f)) p‖ +
    ‖second‖ * ‖iteratedFDeriv ℝ i (Function.uncurry (dx f)) p‖ := by
  have hz := (dz_rapid hf).1
  have hx := (dx_rapid hf).1
  rw [← norm_iteratedFDeriv_fderiv,split hf,iteratedFDeriv_add_apply
    ((first.contDiff.comp hz).of_le (by simp)).contDiffAt
    ((second.contDiff.comp hx).of_le (by simp)).contDiffAt]
  exact (norm_add_le ..).trans (add_le_add
    (first.norm_iteratedFDeriv_comp_left hz.contDiffAt (by simp))
    (second.norm_iteratedFDeriv_comp_left hx.contDiffAt (by simp)))

theorem sobolev (i j : ℕ) :
    ∃ K, Majorant K ∧ ∀ ⦃f : Wave⦄, rapidWave f → WaveError f i j (K f) := by
  induction i with
  | zero =>
    obtain ⟨K,hk,he⟩ := weighted j
    exact ⟨K,hk,fun f hf z x => by
      rw [norm_iteratedFDeriv_zero]
      exact he hf z x⟩
  | succ i ih =>
    obtain ⟨K,hk,he⟩ := ih
    refine ⟨_,(Majorant.scale (norm_nonneg first) (hk.pre .vertical)).add
      (.scale (norm_nonneg second) (hk.pre .angle)),fun f hf z x => ?_⟩
    refine (mul_le_mul_of_nonneg_left (derivative hf i (z,x)) (by positivity : 0 ≤ (1+|z|)^j)).trans ?_
    rw [mul_add,mul_left_comm _ ‖first‖,mul_left_comm _ ‖second‖]
    exact add_le_add (mul_le_mul_of_nonneg_left (he (dz_rapid hf) z x) (norm_nonneg first))
      (mul_le_mul_of_nonneg_left (he (dx_rapid hf) z x) (norm_nonneg second))


end Corner.SupWave
