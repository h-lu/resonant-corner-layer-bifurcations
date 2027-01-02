module
public import Resonant.PulseCoeff.Jets
public import Resonant.ParamTrace.Spatial

@[expose] public noncomputable section
namespace Corner.PulseInput
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up ParamTrace
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}

/-- Affine control lines can leave the cube. The two endpoints used
as coefficients of the affine series always lie in the cube. -/
def sumVec (B : Base N) (p : Pulses N) (j : ControlLine) (z : ℝ × ℝ) : X B :=
  Away.trace B (total p j.1.val) + z.2 • Away.trace B (total p j.2.val)

lemma sum_lift (q : Terms p) (j : ControlLine) :
    Lift B O (fun z => total p (alongControl j z.2)) (sumVec B p j) := by
  have he : (fun z : ℝ × ℝ => total p (alongControl j z.2)) =
      fun z => total p j.1.val + z.2 • total p j.2.val :=
    funext fun z => q.affine j.1.2 j.2.2 z.2
  rw [he]
  intro t _
  refine ⟨(trace_eq B (fun _ _ => (q.smooth j.1.2).contDiffAt)).add
    ((trace_eq B (fun _ _ => (q.smooth j.2.2).contDiffAt)).smul _),?_⟩
  intro x _
  exact ((q.smooth j.1.2).comp contDiff_snd |>.add
    ((contDiff_snd.comp contDiff_fst).smul
      ((q.smooth j.2.2).comp contDiff_snd))).contDiffAt

lemma sum_jets (q : Terms p) (R : Regime ι) {r : ι → Controls} (hr : ∀ i, Box (r i))
    (k : ℕ) : Away.Jets R false k (fun i => Away.trace B (total p (r i))) := by
  have hs (i : ι) : Smooth B.d.closed (total p (r i)) :=
    fun _ _ => (q.smooth (hr i)).contDiffAt
  refine Away.Jets.of_spatial (.of_forall hs)
    (.of_forall fun i => trace_eq B (hs i)) (fun l => ?_) k
  exact ⟨_,Rate.const R ((norm_nonneg _).trans (q.series_bound (show Box 0 by
    simp [Box]) l 0)),.of_forall fun i x _ => q.series_bound (hr i) l x⟩

lemma snd_path (ht : Tendsto σ R.l (𝓝 0)) (n : ℕ) :
    Path R (fun i => (σ i,(0:ℝ))) false n (fun _ z => z.2) :=
  Run.linear (ContinuousLinearMap.snd ℝ ℝ ℝ)
    ((constant_bound ht).prod (Cost.const R 0))

lemma sum_fields (q : Terms p) (ht : Tendsto σ R.l (𝓝 0)) (π₀ : ι → ControlLine) (n k : ℕ) :
    Fields R (fun i => (σ i,(0:ℝ))) false n k (fun i => sumVec B p (π₀ i)) :=
  (Run.fixed (sum_jets q R (fun i => (π₀ i).1.2) k)).add
    ((Run.fixed (sum_jets q R (fun i => (π₀ i).2.2) k)).smul (snd_path ht n))


end Corner.PulseInput
