module
public import Resonant.Isolate.Window
public import Resonant.Away.Average

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 180000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds
variable {B : Base N} {f g φ ψ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
open Away
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {z z' f₀ g₀ : ι → X B} {α β : ι → ℝ}
variable {flat : Bool} {Y W : Type} [NormedAddCommGroup Y] [NormedAddCommGroup W]

lemma norm_cost {f : ι → Y} (hf : Cost R flat f) : Cost R flat (fun i => ‖f i‖) :=
  Cost.of_le hf (Eventually.of_forall fun _ => (Real.norm_of_nonneg (norm_nonneg _)).le)

lemma gain_radius {f : ι → Y} (hf : Cost R false f) {K : ℝ} (hk : 0 < K) :
    ∃ P > (0:ℝ), ∀ᶠ i in R.l, K * R.h i ^ P * ‖f i‖ ≤ 1/2 := by
  obtain ⟨C,hc,he⟩ := Variation.Growth.finish hf R.scale
  have ht : Tendsto (fun i => (K*C)*R.h i) R.l (𝓝 0) := by
    simpa using R.zero.const_mul (K*C)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [he,R.pos,ht.eventually (Iic_mem_nhds
    (show (0:ℝ) < 1/2 by norm_num))] with i hi hp hq
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ K * R.h i ^ (C+1))).trans ?_
  rw [mul_mul_mul_comm,← Real.rpow_add hp,show C+1+-C = 1 by ring,Real.rpow_one]
  exact hq

lemma gain_continuous (hc : Cost R false g₀) (hf : Cost R flat f₀)
    (hw : Cost R flat (fun i => emb B (z i)))
    (he : ∀ᶠ i in R.l, z i = S B (g₀ i*z i + f₀ i)) :
    Cost R flat z := by
  obtain ⟨K,hk,hb⟩ := s_estimate B
  obtain ⟨P,hp,hs⟩ := gain_radius hc hk
  have hr : Tendsto (fun i => R.h i ^ P) R.l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨R.rpow hp,R.pos.mono fun _ hi => Real.rpow_pos_of_pos hi _⟩
  have ht := (norm_cost hf).mul_left (Cost.const R K)
  have hn := (norm_cost hw).mul_left (Cost.power R (-(P*N)))
  have hd := Real.sqrt_pos.mpr (Outside.omega_pos N)
  have hu := (ht.add (hn.mul (Cost.const R (Real.sqrt (omega N))⁻¹))).mul_left (Cost.const R (2:ℝ))
  refine Cost.of_le hu ?_
  filter_upwards [hr.eventually hb,hs,he,R.scale] with i h₁ h₂ h₃ h₄
  have hi := h₄.1
  have hg := h₁ (g₀ i*z i + f₀ i)
  rw [← h₃] at hg
  have hh := hg.trans (add_le_add (mul_le_mul_of_nonneg_left
    ((norm_add_le ..).trans (add_le_add (norm_mul_le ..) le_rfl)) (by positivity)) le_rfl)
  have hl := Real.rpow_le_one hi.le h₄.2 hp.le
  rw [Real.rpow_neg hi.le,Real.rpow_mul hi.le,Real.rpow_natCast]
  refine le_trans ?_ (le_abs_self _)
  rw [div_eq_mul_inv,mul_inv_rev] at hh
  have hq := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hk.le hl) (norm_nonneg (f₀ i))
  linarith only [hh,hq,mul_le_mul_of_nonneg_right h₂ (norm_nonneg (z i))]


section
variable [NormedSpace ℝ Y] [NormedSpace ℝ W] {f : ι → Y} {T : ι → Y →L[ℝ] W}

lemma apply_left (h : Cost R flat T) (g : Cost R false f) :
    Cost R flat (fun i => T i (f i)) :=
  Cost.of_le (Rate.prod g h (Eventually.of_forall fun _ => norm_nonneg _))
    (Eventually.of_forall fun _ => (ContinuousLinearMap.le_opNorm ..).trans_eq (mul_comm ..))

lemma apply_right (h : Cost R false T) (g : Cost R flat f) :
    Cost R flat (fun i => T i (f i)) :=
  Cost.of_le (Rate.prod h g (Eventually.of_forall fun _ => norm_nonneg _))
    (Eventually.of_forall fun _ => ContinuousLinearMap.le_opNorm ..)
end


lemma pair_right (hz : Cost R false z) (hf : Cost R flat f₀) :
    Cost R flat (fun i => pair B (z i) (f₀ i)) := by
  apply Cost.of_le (Rate.prod (hz.clm (emb B)) (hf.clm (emb B))
    (Eventually.of_forall fun _ => norm_nonneg _))
  exact Eventually.of_forall fun i => abs_real_inner_le_norm (emb B (z i)) (emb B (f₀ i))

lemma pair_left (hz : Cost R flat z) (hf : Cost R false f₀) :
    Cost R flat (fun i => pair B (z i) (f₀ i)) :=
  (pair_right hf hz).congr (Eventually.of_forall fun _ => Folds.pair_comm ..)

lemma pair_one (h : pair B v v = 1) : ‖emb B v‖ = 1 := by
  rw [pair_self] at h
  nlinarith [norm_nonneg (emb B v)]

end Corner.Isolate
