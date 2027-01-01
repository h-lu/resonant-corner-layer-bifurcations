module
public import Resonant.RankOne.SpectralStrip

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

namespace SpectralStrip
variable {Y : ℝ} (hs : SpectralStrip B U H₀ i L A₀ c K T p₀ b F W)
include hs

lemma domain (ht : |t| ≤ H₀^p₀) :
    ScalarModel.Domain (params B U i H₀ (H₀^K) t) ((H₀^K)^5)
      (spanY B U i H₀ (H₀^K) t) (H₀^T) (H₀^L) (H₀^b) := (hs.interior _ ht).domain

lemma eigen (ht : |t| ≤ H₀^p₀) (hy : |Y| ≤ H₀^b) :
    let χ := scalarChart B U i H₀ (H₀^K) F W
    OnlyLevel B.d (timeH H₀ t) (χ.u t Y) (H₀^L/3) (χ.μ t Y) ∧
      SignedInertia B.d (timeH H₀ t) (χ.u t Y) i Y := by
  have h := (hs.domain ht).line Y hy
  have hx : |inverseY B U i H₀ (H₀^K) t Y| ≤ H₀^T := h.preimage.le
  have hb := hs.rect.spectrum.band
  exact physical_only (Real.rpow_pos_of_pos hb.pos K) (hb.frame _ ht)
    (hs.graph ht hx) (hs.small _ ht _ hx).le h rfl

lemma complete (ht : |t| ≤ H₀^p₀) :
    CompletionAt B.d U H₀ t ((H₀^K)^5) (H₀^T) (H₀^L) (H₀^b)
      (realChart B U i H₀ (H₀^K) F W) (params B U i H₀ (H₀^K)) (spanY B U i H₀ (H₀^K)) := by
  have hd := hs.domain ht
  have hr := hs.reg _ ht
  refine ⟨hd,hr.1,hr.2,hd.smooth_min hr.1 hr.2,rfl,(hs.minimum ht).2.1,fun _ _ => rfl,
    fun _ hx => Morse.Strip.recover (hs.tests _ ht) hx,?_⟩
  intro y hy
  dsimp only
  rw [realChart,chart_w]
  exact (hs.eigen ht hy).1

lemma spectrum :
    GraphSpectrum B.d U H₀ L T p₀ b (scalarChart B U i H₀ (H₀^K) F W)
      (continuation B U i H₀ (H₀^K)) :=
  graph_spectrum L T p₀ b (fun _ ht => hs.complete (abs_le.mpr ht))

lemma root_inside (ht : |t| ≤ H₀^p₀) (hy : Y^2 = -minimumG B U i H₀ (H₀^K) t) :
    |Y| < H₀^b := by
  have hd := hs.domain ht
  have he : |minimumG B U i H₀ (H₀^K) t| < (H₀^b)^2 / 2 := hd.bound
  apply (sq_lt_sq₀ (abs_nonneg _) hd.radius.le).mp
  rw [sq_abs,hy]
  exact (neg_le_abs _).trans_lt (he.trans (half_lt_self (sq_pos_of_pos hd.radius)))

lemma separated (ht : |t| ≤ H₀^p₀) :
    let χ := scalarChart B U i H₀ (H₀^K) F W
    χ.m t < 0 → (χ.separation t)^2 = -16 * χ.normalized t :=
  (hs.domain ht).separation (hs.reg _ ht).1
end SpectralStrip

end Corner.RankOne
