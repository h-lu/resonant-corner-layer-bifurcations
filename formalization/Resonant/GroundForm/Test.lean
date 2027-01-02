module
public import Resonant.GroundForm.Parts

@[expose] public noncomputable section
namespace Corner.GroundForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T U : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
variable {F G : Strip.Field} {d₁ d₂ : ℝ → ℂ} {U V : Line} {p₀ : Plane} {y₁ y₂ : Meridian.H}

/-- A parity test for the pure slots and an angular derivative test for the other slots. -/
def Tested (h C : ℝ) (k : ℕ) (i j : Axis) (F : Strip.Field) : Prop :=
  ((i = 2 ↔ j = 2) → Sized (evenPart F i j) k (scale h (C*h^2) i j)) ∧
  (i ≠ 2 → j = 2 → Sized (alongX F) k (scale h (C*h) i j)) ∧
  (i = 2 → j ≠ 2 → Sized (alongX F) k (scale h (C*h) i j))

lemma angular_right (hm : ModelSmooth M) (hh : 0 ≤ h) (hc : 0 ≤ C)
    (hD : Rungs.constant M ≤ D) (hF : Slab h F) (hi : i ≠ 2)
    (ht : Sized (alongX F) k (scale h (C*h) i 2)) (hf : f ∈ GroundBand.first S) :
    |energy (entry S F i 2) f| ≤ C*h^2 * gain S k * D^2 * Rungs.weight M h f := by
  have he : scale h (C*h) i 2 = scale h (C*h^2) i 0 := by
    change C*h * FlatForm.wt h i * h = C*h^2 * FlatForm.wt h i * 1
    ring
  rw [he] at ht
  have hb := self hm hh (mul_nonneg hc (sq_nonneg _)) hD (tangential hF).good ht hf
  rw [parts hF hf hi,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
  linarith only [hb,abs_nonneg (energy (entry S F i 2) f)]

lemma compression (hv : Calibrated v) (H : Ground v S γ)
    (hm : ModelSmooth M) (hh : 0 ≤ h) (hc : 0 ≤ C)
    (hD : Rungs.constant M ≤ D) (hF : Slab h F) (ht : Tested h C k i j F)
    (hf : f ∈ GroundBand.first S) :
    |energy (entry S F i j) f| ≤ C*h^2 * gain S k * D^2 * Rungs.weight M h f := by
  by_cases he : i = 2 ↔ j = 2
  · have hb := self hm hh (mul_nonneg hc (sq_nonneg _)) hD (even_slab hF i j).good (ht.1 he) hf
    rw [double hv H hF hf,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
    linarith only [hb,abs_nonneg (energy (entry S F i j) f)]
  by_cases hi : i = 2
  · subst i
    have hj : j ≠ 2 := by tauto
    rw [swap hF.good]
    apply angular_right hm hh hc hD hF hj _ hf
    rw [scale,mul_right_comm,← scale]
    exact ht.2.2 rfl hj
  have hj : j = 2 := by tauto
  subst j
  exact angular_right hm hh hc hD hF hi (ht.2.1 hi rfl) hf

end Corner.GroundForm
