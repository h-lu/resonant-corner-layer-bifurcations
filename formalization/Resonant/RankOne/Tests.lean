module
public import Resonant.RankOne.Tracks

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


open Corner.Germ
variable {J : ℕ → ℕ} {K H₀ δ p₀ : ℝ} {W : ℝ × ℝ → Field N}

lemma height_eq (hd : 0 < δ) (hm : 0 < mass B U i H₀ t)
    (hw : let w := (params B U i H₀ δ t,x/δ^5)
          ScalarModel.W w = w.2 • ScalarModel.vec w.1 +
            ScalarModel.δ w.1^3 • ScalarModel.Z w) :
    height B U i H₀ (δ^4) t x = spanY B U i H₀ δ t ^ 2 *
      ScalarModel.f (params B U i H₀ δ t,x/δ^5) := by
  let h := timeH H₀ t
  have hv : pair B (vector B U i h) (vector B U i h ^ 2) = mass B U i H₀ t := by
    rw [sq]; rfl
  exact ScalarModel.scaled_height (T := op B U i h) (e := err B U h)
    (b := level B U i h) (x := x) hd.ne' hm.ne' hv hw

def heightCurve (B : Base N) (U : Family N) (H : ℕ → ℝ) (J : ℕ → ℕ) (K : ℝ) :=
  track H J (fun i h => height B U i h ((h^K)^4))

namespace Prepared
variable (hp : Prepared B U H J L A₀ c)
include hp

lemma tests (hr : Controlled B U hp.down J K) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ᶠ j in atTop, ∀ t : ℝ, |t| ≤ H j^p →
      Tested B U (J j) (H j) (H j^K) (H j^T) t := by
  refine Morse.Rates.strips hr ScalarModel.f_reg ScalarModel.f_axis
    (g := heightCurve B U H J K) ?_
  filter_upwards [(Morse.Rates.direct_zero hr).eventually ScalarModel.W_split,
    (shrink_fst (regime hp.down)).eventually hp.bounds.positive] with w hw hm
  exact height_eq (i := J w.1.1) (H₀ := H w.1.1) (t := w.1.2) (x := w.2)
    (Real.rpow_pos_of_pos (hp.down.1 _) K) hm hw

lemma regular (K : ℝ) :
    ∀ᶠ p : ℝ in atTop, ∀ᶠ j in atTop, ∀ t : ℝ, |t| ≤ H j^p →
      Regular B U (J j) (H j) (H j^K) t := by
  obtain ⟨ε,he,hs⟩ := interval B hp.reg
  obtain ⟨q,hq⟩ := (short_iff.mp (hp.scope.frames.and ((time_down hp.scope.time).eventually
    (show ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 ε from Ioo_mem_nhdsGT he)))).exists
  filter_upwards [eventually_gt_atTop q] with p hp'
  filter_upwards [hq,shorter hp.down hp'] with j hj hlt t ht
  let O : Opens ℝ := ⟨interior {h | Frame B U h (J j) (H j^L) (H j^A₀) ∧ h ∈ Ioo 0 ε},
    isOpen_interior⟩
  have hO : Patch B U (J j) O (H j^L) (H j^A₀) ε :=
    ⟨hs,fun _ h => (interior_subset h).2,fun _ h => (interior_subset h).1⟩
  apply hO.regular _ (Real.rpow_pos_of_pos (hp.down.1 j) K)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [near_h (hp.down.1 j) hlt ht] with y hy
  obtain ⟨u,hu,rfl⟩ := hy
  exact hj u hu
end Prepared

end Corner.RankOne
