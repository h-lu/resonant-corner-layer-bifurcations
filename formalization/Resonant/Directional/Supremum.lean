module
public import Resonant.Directional.Observe
public import Resonant.Isolate.Trace

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι J : Type} {R : Regime ι} {I : ι → Set ℝ} {n k : ℕ}
  {N : ℕ} {B : Base N} {F : Family N} {V : ℝ → X B} {t : ℝ}


variable {C : ℝ} {s : Set J} {f : ℝ → J × E N → ℝ} {w : ℝ → J → X B}
  {v : J × E N → ℝ}

lemma velocity_cont (hf : UniformFirst (s ×ˢ B.d.closed) f v)
    (hw : ∀ᶠ a in 𝓝 (0:ℝ), ∀ x ∈ s, ∀ y : B.d.closed, f a (x,y) = w a x y)
    {x : J} (hx : x ∈ s) :
    Continuous (fun y : B.d.closed => v (x,y)) := by
  let q := fun a : ℝ => (a⁻¹ • (w a x - w 0 x) : X B)
  have ht : TendstoUniformly (fun a y => q a y) (fun y : B.d.closed => v (x,y)) (𝓝[≠] (0:ℝ)) := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [eventually_mem_nhdsWithin,hw.filter_mono nhdsWithin_le_nhds,
      (hf.2 _ (half_pos hε)).filter_mono nhdsWithin_le_nhds] with a ha hh h₁ y
    have hne : a ≠ 0 := ha
    have he : q a y - v (x,y) = a⁻¹ • (f a (x,y) - f 0 (x,y) - a • v (x,y)) := by
      rw [smul_sub,inv_smul_smul₀ hne,hh x hx y,hw.self_of_nhds x hx y]
      rfl
    rw [dist_comm,dist_eq_norm,he,norm_smul,norm_inv,Real.norm_eq_abs]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h₁ _ ⟨hx,y.2⟩) (by positivity)) ?_
    rw [mul_left_comm,inv_mul_cancel₀ (abs_ne_zero.mpr hne),mul_one]
    exact half_lt_self hε
  exact ht.continuous (Frequently.of_forall fun a => (q a).continuous)

lemma sup_first (hf : FirstBound (s ×ˢ B.d.closed) f C) (hc : 0 ≤ C)
    (hw : ∀ᶠ a in 𝓝 (0:ℝ), ∀ x ∈ s, ∀ y : B.d.closed, f a (x,y) = w a x y) :
    FirstBound s w C := by
  obtain ⟨v,hd,hb⟩ := hf
  let z : J → X B := fun x =>
    if hx : x ∈ s then ⟨fun y => v (x,y),velocity_cont hd hw hx⟩ else 0
  have he (x : J) (hx : x ∈ s) (y : B.d.closed) : z x y = v (x,y) := by
    dsimp only [z]
    rw [dite_eq_left hx]
    rfl
  refine ⟨z,of_remainder ?_,?_⟩
  · intro ε hε
    filter_upwards [hw,hd.2 ε hε] with a ha hv x hx
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y => ?_
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,he x hx,
      ← ha x hx,← hw.self_of_nhds x hx]
    exact hv _ ⟨hx,y.2⟩
  · intro x hx
    refine ⟨(ContinuousMap.norm_le _ hc).mpr fun y => ?_,(ContinuousMap.norm_le _ hc).mpr fun y => ?_⟩
    · rw [← hw.self_of_nhds x hx y]
      exact (hb _ ⟨hx,y.2⟩).1
    · rw [he x hx]
      exact (hb _ ⟨hx,y.2⟩).2
lemma One.sup [TopologicalSpace J] {S : ι → Set J} {f : ι → ℝ → J × E N → ℝ}
    {w : ι → ℝ → J → X B} (h : One R (fun i => S i ×ˢ B.d.closed) f)
    (hs : ∀ᶠ i in R.l, IsCompact (S i))
    (hc : ∀ᶠ i in R.l, ContinuousOn (w i 0) (S i))
    (hw : ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ x ∈ S i, ∀ y : B.d.closed, f i a (x,y) = w i a x y) :
    One R S w := by
  obtain ⟨C,hC,hb⟩ := h.out
  refine One.of_first hs hc hC ?_
  filter_upwards [R.pos,hb,hw] with i hp hi hj
  exact sup_first hi (by positivity) hj

end Corner.Directional
