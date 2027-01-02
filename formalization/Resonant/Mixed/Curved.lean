module
public import Resonant.Mixed.Curvature
public import Resonant.RankOne.Precise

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

open ScalarModel
variable {H₀ β a : ℝ} {j : ℕ} {F : Family N} {W₀' : ℝ × ℝ → Field N}

def Curvature (χ : ScalarChart N) (r e : ℝ) :=
  ∀ t : ℝ, |t| ≤ r →
    |iteratedDeriv 2 χ.m t + (deriv χ.b 0)^2/2| ≤ e ∧
    |iteratedDeriv 2 χ.normalized t + (deriv χ.b 0)^2/2| ≤ e

structure Curved (B : Base N) (U : Family N) (h : ℝ) (i : ℕ)
    (L A₀ c K T p β e : ℝ) (F : Family N) (W : ℝ × ℝ → Field N) : Prop
    extends Precise B U h i L A₀ c K T p β e F W where
  curvature : Curvature (scalarChart B U i h (h^K) F W) (h^p) e

lemma Curved.conclusions (h : Curved B U H₀ j L A₀ c K T p β a F W₀') :
    let χ := scalarChart B U j H₀ (H₀^K) F W₀'
    ∀ t : ℝ, |t| ≤ H₀^p →
      ContinueMode B.d U H₀ t χ.toRealChart ∧ Minimum B.d U H₀ t (H₀^T) χ.toRealChart ∧
      RootEstimates B.d H₀ t L a χ ∧
      |iteratedDeriv 2 χ.m t + (deriv χ.b 0)^2/2| ≤ a ∧
      ContDiffAt ℝ ∞ χ.s t ∧ 0 < χ.s t ∧ |χ.s t - 1| ≤ a ∧
      |iteratedDeriv 2 χ.normalized t + (deriv χ.b 0)^2/2| ≤ a := by
  intro χ t ht
  obtain ⟨hs,hp,he⟩ := h.scale ht
  exact ⟨h.continued ht,h.minimum ht,h.root ht,(h.curvature t ht).1,hs,hp,he,
    (h.curvature t ht).2⟩

lemma measured_unit (B : Base N) (U : Family N) (H : ℕ → ℝ) (J : ℕ → ℕ)
    (K : ℝ) (j : ℕ) (F : Family N) (W : ℝ × ℝ → Field N) :
    measured B U H J K unitValue j =
      (scalarChart B U (J j) (H j) (H j^K) F W).normalized :=
  depthValue_unit _ _

theorem curved (hp : Prepared B U H J L A₀ c)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U) (E : ℝ) :
    ∀ᶠ K : ℝ in atTop, Controlled B U hp.down J K ∧ Scaled B U hp.down J (4*K) ∧
      SeqFlat H (fun j => deriv (minimumG B U (J j) (H j) (H j^K)) 0) ∧
      ∀ᶠ T : ℝ in atTop, ∀ᶠ β : ℝ in atTop, ∀ᶠ p : ℝ in atTop,
        (∀ j : ℕ, ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ H i^p →
          |iteratedDeriv j (scaleFamily (params B U (J i) (H i) (H i^K))) t| ≤ C*H i^(-C)) ∧
        ∀ᶠ j in atTop, ∃ F W, Curved B U (H j) (J j) L A₀ c K T p β (H j^E) F W := by
  have hs := Mixed.shrinking hp hv hl hu
  filter_upwards [hp.precise E,initial hp hs principal,curvature hp hs principal E,
    curvature hp hs principal_unit E,scale_jets hp hv hl hu] with K h hi hc hq hl
  refine ⟨h.1,h.2.1,hi.2,?_⟩
  filter_upwards [h.2.2] with T ht
  filter_upwards [ht] with β hb
  filter_upwards [hb,hc,hq,hl] with p hp hc hq hl
  refine ⟨hl,?_⟩
  filter_upwards [hp,hc,hq] with j hj hc hq
  obtain ⟨F,W,he⟩ := hj
  refine ⟨F,W,he,fun t ht => ⟨hc t ht,?_⟩⟩
  rw [← measured_unit]
  exact hq t ht
end Corner.Mixed
