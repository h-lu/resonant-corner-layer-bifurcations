module
public import Resonant.CubicDecay.Expansion

@[expose] public noncomputable section
namespace Corner.CubicDecay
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


open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

lemma three (M : Cylinder) (h : ℝ) (n : ℕ) (f : Wave) :
    tri M h (tone n f) (tone n f) (tone n f) = osc (3*n) f (Carrier.mult M h (f*f)) := by
  unfold tri osc bracket
  congr 1
  funext z x
  have he : phase ((↑(3*n:ℕ):ℝ)*x) = phase (n*x) * phase (n*x) * phase (n*x) := by
    rw [show (↑(3*n:ℕ):ℝ)*x = n*x + n*x + n*x by push_cast; ring,
      Orbit.phase_add,Orbit.phase_add]
  simp only [Pi.star_apply,star_star,Carrier.mult,Pi.mul_apply,tone,he]
  ring

lemma one (M : Cylinder) (h : ℝ) (n : ℕ) (f : Wave) :
    tri M h (star (tone n f)) (tone n f) (tone n f) =
      osc n (star f) (Carrier.mult M h (f*f)) := by
  unfold tri osc bracket
  congr 1
  funext z x
  simp only [Pi.star_apply,star_star,Carrier.mult,Pi.mul_apply,tone,star_mul]
  linear_combination (star (f z x) * (Corner.multiplier M h z x:ℂ) * phase (n*x) *
    f z x ^ 2) * Orbit.phase_cancel (n*x)

def Bound (M : Cylinder) (h : ℝ) (f : Wave) (C : ℝ) :=
  ∀ α : ℂ, ‖α‖ ≤ 1 → ‖bracket (Quartic.forcing M h f α) (Quartic.realWave f α)‖ ≤ C

theorem oscillation (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (H : WaveGram.Approximation v M S L ψ c C A) (d : ℕ) :
    ∃ B > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n, NearEnergy v M L c h n 0 →
      Bound M h (ψ h n 0) (B*h^d) := by
  obtain ⟨B,hB,he⟩ := pair_estimate hv hd hD hm H d
  refine ⟨8*B,by positivity,WaveBounds.uniform H.ready ?_⟩
  filter_upwards [he] with q hq α ha
  have h₁ := hq.1
  have h₂ := hq.2
  rw [← one,actual,tone_cancel] at h₁
  rw [← three,actual,tone_cancel] at h₂
  rw [mul_assoc]
  exact real_bound q.band.valid q.frame.1 ha h₂ h₁

end Corner.CubicDecay
