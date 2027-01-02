module
public import Resonant.Density.Relative
public import Resonant.Recurrence.Return

@[expose] public noncomputable section
namespace Corner.Density
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B : Base N} {x y : E N} {D : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b c k h r s t H₀ C ε L A : ℝ} {u v w z : X B} {H : ℕ → ℝ}
  {v₀ : Normal} {U V : Family N} {σ : Bool}
  {ι : Type} {l : Filter ι}
open Common Crossing RankOne Isolate Recurrence
variable {G : Stage B} {F : Series B v₀ D H L A} {R : Regime ι} {S : ι → Stage B} {K : ℝ}


lemma power_inside (hh : 0 < H₀) (hh' : H₀ ≤ 1/2)
    (hC : (↑(2*M):ℝ) ≤ C) (ht : H₀ / 2 ≤ h) (σ : Bool) :
    |H₀^C * sign σ| ≤ h^M := by
  rw [abs_mul,sign_abs,mul_one,abs_of_pos (Real.rpow_pos_of_pos hh C)]
  refine (Real.rpow_le_rpow_of_exponent_ge hh (by linarith) hC).trans ?_
  rw [Real.rpow_natCast,pow_mul]
  have hl : H₀^2 ≤ h := (by nlinarith : H₀^2 ≤ H₀/2).trans ht
  exact pow_le_pow_left₀ (sq_nonneg _) hl _

def NoRoot (G : Stage B) (g : Field N) (σ : Bool) (M : ℕ) (H₀ s C : ℝ) :=
  ∀ t : ℝ, |t| ≤ H₀^s → (σ = false → t = 0) →
    ¬ ∃ w, ‖w‖ ≤ (timeH H₀ t)⁻¹ * (3 * timeH H₀ t ^ M) ∧
      (direction G g (timeH H₀ t) σ (H₀^C)).equation σ w

lemma outside (hg : OneSided.Probe B.d D r H₀ g)
    (hq : Smooth B.d.closed (trial G g σ (H₀^C)))
    (he : NoRoot G g σ M H₀ s C)
    (hp : ∀ t : ℝ, |t| ≤ H₀^s →
      Prepared B.d D U G.p G.ref M H₀ (timeH H₀ t) ∧ timeH H₀ t ≤ 1 ∧
      |H₀^C * sign σ| ≤ timeH H₀ t ^ M ∧
      SupLE G.base.d (residual G.base.d G.ref (timeH H₀ t)) (timeH H₀ t ^ M) ∧
      G.frame (timeH H₀ t) a b) :
    restricted B hq ∉ bad B D U M H₀ s σ := by
  rintro ⟨t,ht,ht',u,hu,hf,hn⟩
  obtain ⟨hr,hh,ha,hg',hm⟩ := hp t ht
  obtain ⟨w,hw,hw'⟩ := recover_root (σ := σ) (G := G) hq hf hu hn hr hh
    (hg.sup G.p ha) hg' hm
  rw [scaled hg.smooth.continuous.continuousOn hq] at hw'
  exact he t ht ht' ⟨w,hw,hw'⟩

lemma exclusions (B : Base N) (hv : Calibrated v₀) (hD : Label B.d D)
    (hh : Down H) (hr : 0 < r) (L A : ℝ) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∀ σ, ∀ᶠ C : ℝ in atTop,
      ∀ F : Series B v₀ D H L A, ∀ᶠ i in atTop,
        NoRoot (atIndex F i) (bumpAt r (F,i)) σ M (H i) s C := by
  have ht := eventually_all.mpr fun σ =>
    exclusion (estimates B hv hD hh L A) (good B hv hD hh hr L A) σ
  filter_upwards [ht] with M hM
  exact eventually_all.mpr hM

end Corner.Density
