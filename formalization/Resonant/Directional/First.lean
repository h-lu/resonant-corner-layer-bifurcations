module
public import Corner.Directions

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {X Y Z W : Type}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {s : Set X} {f : ℝ → X → Y} {v : X → Y} {g : ℝ → X → Z} {w : X → Z}
  {C : ℝ}


lemma of_remainder (he : ∀ ε > (0 : ℝ), ∀ᶠ a in 𝓝 (0 : ℝ), ∀ x ∈ s,
    ‖f a x - f 0 x - a • v x‖ ≤ ε * |a|) : UniformFirst s f v := by
  refine ⟨fun x hx => ?_,he⟩
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [he c hc] with a ha
  simpa only [zero_add,Real.norm_eq_abs] using ha x hx

lemma pair_first (hf : UniformFirst s f v) (hg : UniformFirst s g w) :
    UniformFirst s (fun a x => (f a x,g a x)) (fun x => (v x,w x)) := by
  apply of_remainder
  intro ε hε
  filter_upwards [hf.2 ε hε,hg.2 ε hε] with a ha hb x hx
  rw [Prod.norm_def]
  exact max_le (ha x hx) (hb x hx)

lemma increment (hf : UniformFirst s f v) (hv : ∀ x ∈ s, ‖v x‖ ≤ C) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ x ∈ s, ‖f a x - f 0 x‖ ≤ (1+C)*|a| := by
  filter_upwards [hf.2 1 one_pos] with a ha x hx
  have h := norm_sub_le_norm_sub_add_norm_sub (f a x - f 0 x) (a • v x) 0
  rw [sub_zero,sub_zero,norm_smul,Real.norm_eq_abs] at h
  exact h.trans ((add_le_add (ha x hx) (mul_le_mul_of_nonneg_left (hv x hx) (abs_nonneg _))).trans_eq (by ring))

lemma uniform_close (hf : FirstBound s f C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ x ∈ s, ‖f a x - f 0 x‖ < ε := by
  obtain ⟨v,hf,hv⟩ := hf
  have ht : Tendsto (fun a : ℝ => (1+C)*|a|) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_abs.tendsto (0:ℝ)).const_mul (1+C))
  filter_upwards [ht.eventually (gt_mem_nhds hε),increment hf (fun x hx => (hv x hx).2)]
    with a ha hb x hx
  exact (hb x hx).trans_lt ha

variable [TopologicalSpace X] {x : X}

def near (s : Set X) (x : X) : Filter (ℝ × X) := 𝓝 0 ×ˢ 𝓝[s] x

lemma tube {P : ℝ → X → Prop} (hs : IsCompact s)
    (h : ∀ x ∈ s, ∀ᶠ z in near s x, P z.1 z.2) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ x ∈ s, P a x := by
  let S := {z : ℝ × X | z.2 ∈ s → P z.1 z.2}
  have hd : {(0:ℝ)} ×ˢ s ⊆ interior S := by
    rintro ⟨a,x⟩ ⟨ha,hx⟩
    obtain rfl : a = 0 := ha
    have hp := h x hx
    rw [near,← nhdsWithin_univ (0:ℝ),← nhdsWithin_prod_eq,eventually_nhdsWithin_iff] at hp
    exact mem_interior_iff_mem_nhds.mpr (hp.mono fun _ hi hy => hi ⟨trivial,hy⟩)
  obtain ⟨A,D,ho,_,ht,hw,he⟩ := generalized_tube_lemma isCompact_singleton hs isOpen_interior hd
  exact (ho.eventually_mem (ht (mem_singleton _))).mono fun a ha x hx =>
    interior_subset (he (show (a,x) ∈ A ×ˢ D from ⟨ha,hw hx⟩)) hx

lemma near_of_uniform {P : ℝ → X → Prop}
    (h : ∀ᶠ a in 𝓝 (0:ℝ), ∀ y ∈ s, P a y) :
    ∀ᶠ z in near s x, P z.1 z.2 :=
  ((tendsto_fst.eventually h).and (tendsto_snd.eventually eventually_mem_nhdsWithin)).mono
    fun _ hi => hi.1 _ hi.2

lemma tend (hf : FirstBound s f C) (hc : ContinuousWithinAt (f 0) s x) :
    Tendsto (Function.uncurry f) (near s x) (𝓝 (f 0 x)) := by
  have ht : Tendsto (fun z : ℝ × X => f z.1 z.2 - f 0 z.2) (near s x) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    simp only [dist_zero_right]
    exact near_of_uniform (uniform_close hf hε)
  simpa only [zero_add,sub_add_cancel,Function.comp_def,Function.uncurry_def] using
    ht.add (hc.tendsto.comp (tendsto_snd (f := 𝓝 (0:ℝ))))
end Corner.Directional
