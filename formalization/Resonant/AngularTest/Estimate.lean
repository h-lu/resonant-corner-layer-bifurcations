module
public import Resonant.AngularTest.Value

@[expose] public noncomputable section
namespace Corner.AngularTest
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}
open GroundSlice
open SmallEnergy
variable {u' w' w'' f' : graph S.A} {R : Strip.Field}
open AngularCut
variable {L₀ R₀ R₁ r₀ r₁ T₀ E₀ : ℝ}

def penalty (S : Scale) (γ C D : ℝ) := C + D + C*gain S γ C

def bound (S : Scale) (γ C D : ℝ) (p q h E₀ : ℝ) :=
  D^2 * p * (penalty S γ C D * q + C * extra S γ E₀ + h)

lemma bound_mono (hc : 0 < C) (hd : 0 < D) (hh : 0 < h)
    (hp : 0 ≤ r) (hq : 0 ≤ s) (hp' : r ≤ r₀) (hq' : s ≤ r₁) :
    bound S γ C D r s h E₀ ≤ bound S γ C D r₀ r₁ h E₀ := by
  have hz : 0 ≤ penalty S γ C D := by unfold penalty gain; positivity
  have hy : 0 ≤ extra S γ E₀ := Real.sqrt_nonneg _
  unfold bound
  exact mul_le_mul (mul_le_mul_of_nonneg_left hp' (sq_nonneg _))
    (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hq' hz) _) _)
    (by positivity) (mul_nonneg (sq_nonneg _) (hp.trans hp'))

lemma estimate (H : State v S M h m γ C D f w) (K : Gate F B)
    (hf : Rep (J S.A f) (pureWave S d₁)) (hd : Circular d) (ha : Fixed F d)
    (hg : Rep (J S.A g) (pureWave S d))
    (hu : Mask F f f') (hw : Mask F w w')
    (hl : 5 * margin S γ * (AngularCut.size M h w' / h)^2 ≤
      C^2 / margin S γ * Rungs.weight M h f' + E₀) :
    |AngularCut.test d d₁| ≤ bound S γ C D (AngularCut.size M h g) (AngularCut.size M h f') h E₀ := by
  have hv := root_bound H.ground hl
  refine (divide H (test_raw H K.toWindow hf hd ha hg hu hw)).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg D) (size_nn M h g)))
  unfold penalty
  linarith only [mul_le_mul_of_nonneg_left hv H.sharp.pos.le]

def ramp (v : Normal) (S : Scale) (D T₀ R₀ h : ℝ) := width v S*T₀ + h*D*R₀

lemma ramp_zero (v : Normal) (S : Scale) (D T₀ R₀ : ℝ) :
    Tendsto (ramp v S D T₀ R₀) (𝓝[>] (0:ℝ)) (𝓝 (width v S*T₀)) := by
  unfold ramp
  simpa using ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
    Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const D |>.mul_const R₀ |>.const_add (width v S*T₀))

def cost (v : Normal) (S : Scale) (γ C D : ℝ) :=
  D^2 * (width v S)^2 * penalty S γ C D

lemma cost_nn (v : Normal) (S : Scale) (γ : ℝ) (hc : 0 < C) (hd : 0 < D) :
    0 ≤ cost v S γ C D := by unfold cost penalty gain; positivity

def rate (v : Normal) (S : Scale) (γ C D A B E₀ : ℝ) (k : ℕ) (T₀ R₀ L₀ h : ℝ) :=
  bound S γ C D (ramp v S D T₀ R₀ h) (ramp v S D L₀ (A+B) h) h (AngularCut.error A B D E₀ k h)

lemma limit (v : Normal) (S : Scale) (γ C D A B E₀ : ℝ) (k : ℕ) (T₀ R₀ L₀ : ℝ) :
    Tendsto (rate v S γ C D A B E₀ k T₀ R₀ L₀) (𝓝[>] (0:ℝ)) (𝓝 (cost v S γ C D*T₀*L₀)) := by
  have ht := ramp_zero v S D T₀ R₀
  have hu := ramp_zero v S D L₀ (A+B)
  have hx := ((AngularCut.error_zero A B D E₀ k).div_const (5 * margin S γ)).sqrt
  have hh : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he := (ht.const_mul (D^2)).mul (((hu.const_mul (penalty S γ C D)).add (hx.const_mul C)).add hh)
  simp only [zero_div,Real.sqrt_zero,mul_zero,add_zero] at he
  rw [show cost v S γ C D*T₀*L₀ = D^2*(width v S*T₀)*(penalty S γ C D*(width v S*L₀))
    by unfold cost; ring]
  exact he

end Corner.AngularTest
