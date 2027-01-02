module
public import Resonant.Duo.Combine

@[expose] public noncomputable section
namespace Corner.Duo
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}
open Passage
variable {α β α' β' : ℂ} {I : Finset ℕ} {c₀ : ℕ → ℂ}


lemma singleton (ht : ¬ Passage.Two f₀ a r) : ∃ i, ∀ j, |f₀ j - a| < r → j = i := by
  by_cases hx : ∃ i, |f₀ i - a| < r
  · obtain ⟨i,hi⟩ := hx
    exact ⟨i,fun j hj => Classical.byContradiction fun hji => ht ⟨j,i,hji,hj.le,hi.le⟩⟩
  exact ⟨0,fun j hj => (hx ⟨j,hj⟩).elim⟩

def Pair (M : Cylinder) (h : ℝ) (T : Op S) (a b ε : ℝ) :=
  ∃ u w, Independent u w b ∧ Residual M h T a ε u ∧ Residual M h T a ε w

theorem Pair.two (H : Pair M h P.T a b ε) (R : Resolution P)
    (hc : Controls P M h) (hr : 0 < r) (hu : r ≤ 1)
    (hk : 0 ≤ K) (ha : a + S.d ≤ K) (ht : 16 * ε^2 * (1+K) < r^2 * b) :
    Passage.Two R.val a r := by
  by_contra hn
  obtain ⟨i,hi⟩ := singleton hn
  obtain ⟨u,w,hw,hu',hw'⟩ := H
  have he : ∃ z, b/2 ≤ Rayleigh.mass z ∧ Residual M h P.T a (2*ε) z ∧ coeff R z i = 0 := by
    rcases le_total ‖coeff R u i‖ ‖coeff R w i‖ with ho|ho
    · exact avoid_one R i hw hu' hw' ho
    exact avoid_one R i hw.swap hw' hu' ho
  obtain ⟨z,hz,hg,h₀⟩ := he
  have hx : Outside R a r z z :=
    ⟨fun j hj => by rw [hi j hj]; exact h₀,fun _ => Or.inl rfl⟩
  linarith only [ht,hx.mass hc hg hr hu hk ha,mul_le_mul_of_nonneg_left hz (sq_nonneg r)]

def Uniform (v : Normal) (M : Cylinder) (S : Scale) :=
  ∃ b > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t : Param, ∀ n : ℕ,
    meridianK M h n ∈ Icc (low v) (high v) →
    Pair M h (family S M h t 0) (aim (bulk v M h) (h * avg (betaZero v M)) t n) b (C*h^2)


end Corner.Duo
