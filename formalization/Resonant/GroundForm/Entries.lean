module
public import Resonant.GroundForm.Multiplier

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

def scale (h c : ℝ) (i j : Axis) := c * FlatForm.wt h i * FlatForm.wt h j

lemma scale_nn (hh : 0 ≤ h) (hc : 0 ≤ c) (i j : Axis) : 0 ≤ scale h c i j :=
  mul_nonneg (mul_nonneg hc (FlatForm.wt_nonneg hh _)) (FlatForm.wt_nonneg hh _)

lemma factor (hm : ModelSmooth M) (hh : 0 ≤ h) (hc : 0 ≤ c)
    (hf : Rungs.constant M ≤ D) (i j : Axis) (u w : graph S.A) :
    scale h c i j * (‖slot S i u‖ * ‖slot S j w‖) ≤ c * D^2 *
      Real.sqrt (Rungs.weight M h w) * Real.sqrt (Rungs.weight M h u) := by
  have hD := (constant_pos hm).trans_le hf
  have hs (v : graph S.A) (a : Axis) := (slot_size hm h v a).trans
    (mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg _))
  have he := mul_le_mul (hs u i) (hs w j)
    (mul_nonneg (FlatForm.wt_nonneg hh j) (norm_nonneg _)) (by positivity)
  calc
    _ = c * ((FlatForm.wt h i * ‖slot S i u‖) * (FlatForm.wt h j * ‖slot S j w‖)) := by
      unfold scale; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he hc).trans_eq (by ring)

lemma general (hm : ModelSmooth M) (hh : 0 ≤ h) (hc : 0 ≤ c)
    (hD : Rungs.constant M ≤ D) (hg : Good F) (hF : ∀ p, |F p| ≤ scale h c i j)
    (u w : graph S.A) :
    ‖⟪u,entry S F i j w⟫_ℂ‖ ≤ c * D^2 *
      Real.sqrt (Rungs.weight M h w) * Real.sqrt (Rungs.weight M h u) := by
  rw [entry_pair]
  refine ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
    (FlatForm.mult_bound hg hF _) (norm_nonneg _))).trans ?_
  rw [mul_left_comm]
  exact factor hm hh hc hD i j u w

lemma mixed (hm : ModelSmooth M) (hh : 0 ≤ h) (hc : 0 ≤ c)
    (hD : Rungs.constant M ≤ D) (hg : Good F) (hF : Sized F k (scale h c i j))
    (hf : f ∈ GroundBand.first S) (w : graph S.A) :
    ‖⟪w,entry S F i j f⟫_ℂ‖ ≤ c * gain S k * D^2 *
      Real.sqrt (Rungs.weight M h f) * Real.sqrt (Rungs.weight M h w) := by
  rw [entry_pair]
  refine ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
    (first_bound hf hg hF (scale_nn hh hc i j) j) (norm_nonneg _))).trans ?_
  have he := factor hm hh (mul_nonneg hc (gain_pos S k).le) hD i (baseSlot j) w f
  rw [scale,same_weight] at he
  exact le_trans (le_of_eq (by unfold scale; ring)) he

lemma self (hm : ModelSmooth M) (hh : 0 ≤ h) (hc : 0 ≤ c)
    (hD : Rungs.constant M ≤ D) (hg : Good F) (hF : Sized F k (scale h c i j))
    (hf : f ∈ GroundBand.first S) :
    |energy (entry S F i j) f| ≤ c * gain S k * D^2 * Rungs.weight M h f := by
  have he := mixed hm hh hc hD hg hF hf f
  rw [mul_assoc,Real.mul_self_sqrt (weight_nn ..)] at he
  exact (Complex.abs_re_le_norm _).trans he

end Corner.GroundForm
