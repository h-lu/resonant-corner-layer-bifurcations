module
public import Resonant.ShapeFrame.Smooth
public import Resonant.ShapeBox.Rotation

@[expose] public noncomputable section
namespace Corner.ShapeZone
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh ShapePair Away Mixed JetPull
open PairResolvent (coercive)
open ShapeCount (Ready)
variable {B : Block v P} {σ τ : Bool} {γ D A : ℝ}
  {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}

/-- A slightly enlarged frequency range permitting small logarithmic changes. -/
structure Zone (v : Normal) (K : Set ℝ) (γ : ℝ) (d : ι → ℝ)
    (R : Regime ι) (N M : ι → ℕ) : Prop where
  shape : ∀ᶠ i in R.l, d i ∈ K
  bound : ∀ᶠ i in R.l, PairResolvent.center v (d i) (R.h i) (N i) (M i) ≤ γ/4
  high : ∀ᶠ i in R.l, R.h i^(-1/3:ℝ) ≤ 2 * (N i:ℝ)

def momentum (ρ h : ℝ) (n : ℕ) := h*ρ*n
def step (ρ : ℝ) (n : ℕ) := (ρ*n)⁻¹
def ceiling (v : Normal) (γ : ℝ) := Real.sqrt (v.a + γ/4)

lemma caps (hb : PairResolvent.center v ρ h n m ≤ γ/4) :
    momentum ρ h n ≤ ceiling v γ ∧ h*m ≤ ceiling v γ := by
  rw [PairResolvent.center] at hb
  unfold momentum ceiling
  exact ⟨Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (h*m)]),
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (h*ρ*n)])⟩

namespace Zone
variable (Z : Zone v K γ d R N M) (H : Ready B K S γ C ε)
include Z H

lemma inside : ∀ᶠ i in R.l, d i ∈ interior B.K := Z.shape.mono fun _ hi => H.inside hi

lemma pos : ∀ᶠ i in R.l, 0 < d i :=
  (Z.inside H).mono fun _ hi => (B.smooth (B.inside (interior_subset hi))).1

lemma point : ∀ᶠ i in R.l, ShapeSpeed.Control B S (d i,R.h i) γ C C :=
  (Z.shape.and (R.down.eventually (Ioo_mem_nhdsGT H.interval.positive))).mono fun _ hi =>
    H.point _ hi.1 _ hi.2

lemma box : ∀ᶠ i in R.l, (d i,R.h i) ∈ B.box ε :=
  (Z.inside H).and (R.down.eventually (Ioo_mem_nhdsGT H.interval.positive))

omit H in
lemma grows : Tendsto (fun i => (N i:ℝ)) R.l atTop := by
  have ht := (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-1/3:ℝ) < 0)).comp R.down
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [ht.eventually (eventually_ge_atTop (2*b)),Z.high] with i hi hj
  exact le_of_mul_le_mul_left (hi.trans hj) (by norm_num : (0:ℝ) < 2)

omit H in
lemma nonzero : ∀ᶠ i in R.l, N i ≠ 0 :=
  (Z.grows.eventually (eventually_gt_atTop 0)).mono fun _ hi => by exact_mod_cast hi.ne'

lemma space (A : ℝ) : ∀ᶠ i in R.l, Space (d i) (R.h i) γ A (N i) := by
  obtain ⟨D,hD,hb⟩ := SmallBand.uniform_inverse B
  have ht : Tendsto (fun i => 2*width A (R.h i)) R.l (𝓝 0) := by
    simpa [width] using (((R.zero.pow 2).const_mul (A+1)).const_mul 2)
  filter_upwards [Z.grows.eventually (eventually_gt_atTop (D^2*|4*(A+1)|)),Z.inside H,Z.pos H,
    ht.eventually (gt_mem_nhds (div_pos H.ground.pos (by norm_num : (0:ℝ) < 8)))]
    with i hn hr hp hs
  refine ⟨?_,hs⟩
  rw [← div_lt_iff₀' (sq_pos_of_pos hp),div_eq_inv_mul,← inv_pow]
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (hb _ (interior_subset hr)) 2) (abs_nonneg _))) hn

lemma rim : ∀ᶠ i in R.l, Rim (B.levels (d i)) (R.h i) (N i) (M i)
    (PairResolvent.center v (d i) (R.h i) (N i) (M i)) (width (coefficient S γ C) (R.h i)) := by
  filter_upwards [Z.point H,Z.space H (coefficient S γ C),Z.bound] with i hi hs hb
  exact (ShapePair.margin hi hs (m := M i) hb).rim hi.valid.hp
    (width_pos hi.coefficient_pos hi.valid.hp)

lemma pair : ∀ᶠ i in R.l, PairFrame v (B.Y (d i)) (B.levels (d i)) (R.h i) (N i) (M i)
    (ShapeFrame.waves B (d i) (R.h i) (N i) (M i)) ∧
    Compass.Oriented (ShapeFrame.seed v (N i)) (ShapeFrame.waves B (d i) (R.h i) (N i) (M i)) := by
  filter_upwards [Z.point H,Z.rim H,Z.nonzero] with i hi hr hn
  exact ShapeFrame.choice B.cal hr hn H.ground.potential hi.valid (fun k => hi.ordered k _)

end Zone

end Corner.ShapeZone
