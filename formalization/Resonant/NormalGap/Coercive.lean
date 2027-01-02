module
public import Resonant.NormalGap.Integrated

@[expose] public noncomputable section
namespace Corner.NormalGap
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
lemma absorb {m p e : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e) (hp : -C*m ≤ p)
    (hε : ε ∈ Ioc (0:ℝ) 1) (ht : ε*(M+7+2*C) ≤ γ) (hl : l ≤ ε)
    (hg : (γ-2*ε-ε^2-M*ε)*m ≤ (1+ε)*e + p) :
    ε/3 * (e + m) ≤ e + p - l*m := by
  have h₁ := mul_le_mul_of_nonneg_right ht hm
  have h₂ := mul_le_mul_of_nonneg_left hp hε.1.le
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hε.1.le hε.2) hm
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hm)
    (show 0 ≤ 1+2*ε by linarith [hε.1])
  have hi : ε*(e+m) ≤ (1+2*ε)*(e+p-l*m) := by
    linarith only [h₁,h₂,h₃,h₄,hg]
  have hn : 0 ≤ e+p-l*m := nonneg_of_mul_nonneg_right
    ((mul_nonneg hε.1.le (add_nonneg he hm)).trans hi) (by linarith [hε.1] : 0 < 1+2*ε)
  linarith only [hi,mul_le_mul_of_nonneg_right hε.2 hn]

lemma coercive_at (hv : Calibrated v) (hu : Counting.Lower d U c C h)
    (hl : Label d D) (hy : y ∈ d.surface) (hc : Cut χ d.r₀)
    (hg : Gap v d D γ M) (hp : Ready v d D U χ γ ε h k)
    (hε : ε ∈ Ioc (0:ℝ) 1) (ht : ε*(M+7+2*C) ≤ γ)
    (hf : Local d f) (ho : Orth v d D χ h y f) (hl' : l ≤ ε) :
    ε/3 * (energy d h y f + mass d y f) ≤
      energy d h y f + potentialEnergy d U h y f - l * mass d y f := by
  apply absorb (mass_nonneg hu.geom hy f) (energy_nonneg hu.geom hy h f)
    (low hu hy hf) hε ht hl'
  have h₁ := hg.bound _ hy h hu.pos (test d y k f) (test_reg hu.geom hy hp.cut hf)
    (test_compact hp.cut)
  have h₂ := charge hv hu.geom hl hy hc hp hf ho hg.cost.le hε.1.le
  have h₃ := compare hv hu hl hy hp hε.1.le hf
  linarith only [h₁,h₂,h₃]

def Coercive (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N)
    (χ : Line) (δ h : ℝ) :=
  ∀ y ∈ d.surface, ∀ f, Local d f → Orth v d D χ h y f → ∀ l ≤ δ,
    δ * (energy d h y f + mass d y f) ≤
      energy d h y f + potentialEnergy d U h y f - l * mass d y f

theorem coercivity (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hc : Cutoff χ d.r₀ a) :
    ∃ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Coercive v d D U χ δ h := by
  obtain ⟨γ,M,hg⟩ := gap hv hd hl
  obtain ⟨c,_,C,_,hz⟩ := Counting.lower hd hu.1 hu.2.2.1
  have hi : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioc 0 1 := Ioc_mem_nhdsGT one_pos
  obtain ⟨ε,hε,ht⟩ := (hi.and (tiny_mul hg.pos (M+7+2*C))).exists
  refine ⟨ε/3,by linarith [hε.1],?_⟩
  filter_upwards [hz,ready hv hd hu hc γ hε.1] with h h₁ h₂ y hy f hf ho l hl'
  obtain ⟨k,hk⟩ := h₂
  exact coercive_at hv h₁ hl hy hc.cut hg hk hε ht hf ho (by linarith [hε.1])


end Corner.NormalGap
