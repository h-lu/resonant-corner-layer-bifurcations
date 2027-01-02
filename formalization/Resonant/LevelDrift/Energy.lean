module
public import Resonant.LevelDrift.Segment

@[expose] public noncomputable section
namespace Corner.LevelDrift
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}

variable {H T U E : ℝ}

open Away
variable {ι : Type} {R : Regime ι} {τ₁ μ₁ : ι → ℝ} {n₁ m₁ : ι → ℕ} {σ₁ : ι → Bool}
  {F : Line}

lemma energy_zero (hw : Waves v M L ψ)
    (ha : ∀ᶠ i in R.l, admissible M (m₁ i))
    (hl : Tendsto (fun i => L (R.h i) (n₁ i) (m₁ i) (σ₁ i)) R.l (𝓝 0)) :
    Tendsto (fun i => energy v M (n₁ i) (m₁ i) (R.h i)) R.l (𝓝 0) := by
  obtain ⟨c,hc,C,hC,ε,hε,_,_,he,_⟩ := hw.2.2
  apply squeeze_zero_norm' (a := fun i =>
    drift v M C * R.h i + |L (R.h i) (n₁ i) (m₁ i) (σ₁ i)|)
  · filter_upwards [R.scale,ha,hl.abs.eventually (by simpa using gt_mem_nhds hc),
      R.zero.eventually (gt_mem_nhds hε)] with i hi hm hx ht
    have hn : NearEnergy v M L c (R.h i) (n₁ i) (m₁ i) := ⟨hm,.inr ⟨σ₁ i,hx.le⟩⟩
    have hd := error (he (R.h i) ⟨hi.1,ht⟩).1 hC hi hn (σ₁ i)
    refine (norm_le_norm_sub_add _ (L (R.h i) (n₁ i) (m₁ i) (σ₁ i))).trans ?_
    rw [norm_sub_rev,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add_left hd _
  · simpa using (R.zero.const_mul (drift v M C)).add hl.abs

lemma along (ht : Tendsto τ₁ R.l (𝓝 0))
    (he : Tendsto (fun i => energy v M (n₁ i) (m₁ i) (timeH (R.h i) (τ₁ i))) R.l (𝓝 0)) :
    Tendsto (fun z => energy v M (n₁ z.1) (m₁ z.1) z.2) (path R τ₁).l (𝓝 0) := by
  have h := (((ratio ht).pow 2).mul ((he.add_const v.a).comp (first R τ₁))).sub_const v.a
  rw [one_pow,one_mul,zero_add,sub_self] at h
  refine h.congr' ?_
  filter_upwards [(first R τ₁).eventually (Isolate.move ht).pos] with z hz
  have hp : 0 < timeH (R.h z.1) (τ₁ z.1) := hz
  simp only [Function.comp_apply,energy,sub_add_cancel,← mul_pow,div_mul_cancel₀ _ hp.ne',
    ← mul_assoc]

end Corner.LevelDrift
