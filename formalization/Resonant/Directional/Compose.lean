module
public import Resonant.Directional.First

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


variable [TopologicalSpace X] {G : Y → Z}

lemma taylor (hs : IsCompact s) (hf : FirstBound s f C) (hc : ContinuousOn (f 0) s)
    (hg : ∀ x ∈ s, ContDiffAt ℝ 1 G (f 0 x)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ x ∈ s,
      ‖G (f a x) - G (f 0 x) - fderiv ℝ G (f 0 x) (f a x - f 0 x)‖ ≤
        ε * ‖f a x - f 0 x‖ := by
  apply tube hs
  intro x hx
  have ht := tend hf (hc x hx)
  have hu : Tendsto (fun z : ℝ × X => f 0 z.2) (near s x) (𝓝 (f 0 x)) :=
    (hc x hx).tendsto.comp tendsto_snd
  have h := hg x hx
  let A := fderiv ℝ G (f 0 x)
  have hd := h.hasStrictFDerivAt (h.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have he := (h.continuousAt_fderiv one_ne_zero).tendsto.comp hu
  filter_upwards [(ht.prodMk_nhds hu).eventually (hd.isLittleO.def (half_pos hε)),
    he.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with z hz h₁
  rw [dist_eq_norm,norm_sub_rev] at h₁
  let r := f z.1 z.2 - f 0 z.2
  let D := fderiv ℝ G (f 0 z.2)
  let y := G (f z.1 z.2) - G (f 0 z.2)
  have h₂ : ‖y - A r‖ ≤ ε / 2 * ‖r‖ := hz
  have h₃ : ‖(A-D) r‖ ≤ ε / 2 * ‖r‖ :=
    ((A-D).le_opNorm _).trans (mul_le_mul_of_nonneg_right h₁.le (norm_nonneg _))
  change ‖y - D r‖ ≤ ε * ‖r‖
  rw [show y - D r = (y-A r)+(A-D) r by rw [sub_apply]; abel]
  exact (norm_add_le ..).trans ((add_le_add h₂ h₃).trans_eq (by ring))

lemma compose (hs : IsCompact s) (hf : UniformFirst s f v)
    (hc : ContinuousOn (f 0) s) (hv : ∀ x ∈ s, ‖f 0 x‖ ≤ C ∧ ‖v x‖ ≤ C)
    (hg : ∀ x ∈ s, ContDiffAt ℝ 1 G (f 0 x)) :
    UniformFirst s (fun a x => G (f a x)) (fun x => fderiv ℝ G (f 0 x) (v x)) := by
  have hd : ContinuousOn (fun x => fderiv ℝ G (f 0 x)) s :=
    fun x hx => ((hg x hx).continuousAt_fderiv one_ne_zero).comp_continuousWithinAt (hc x hx)
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hd
  let D := |C|+|M|+1
  have hD : 0 < D := by unfold D; positivity
  apply of_remainder
  intro ε hε
  have hp : 0 < ε / D := div_pos hε hD
  filter_upwards [taylor hs ⟨v,hf,hv⟩ hc hg hp,hf.2 _ hp,increment hf (fun x hx => (hv x hx).2)]
    with a ha hb hi x hx
  let A := fderiv ℝ G (f 0 x)
  let u := f a x - f 0 x
  let y := G (f a x) - G (f 0 x)
  have h₁ : ‖A (u - a • v x)‖ ≤ |M| * (ε / D * |a|) :=
    (A.le_opNorm _).trans (mul_le_mul ((hM x hx).trans (le_abs_self M))
      (hb x hx) (norm_nonneg _) (abs_nonneg _))
  have h₂ : ‖y - A u‖ ≤ ε / D * ((1+|C|) * |a|) :=
    (ha x hx).trans (mul_le_mul_of_nonneg_left ((hi x hx).trans
      (mul_le_mul_of_nonneg_right (by gcongr; exact le_abs_self C) (abs_nonneg _))) hp.le)
  change ‖y - a • A (v x)‖ ≤ ε * |a|
  rw [show y - a • A (v x) = y - A u + A (u - a • v x) by rw [map_sub A u,map_smul]; abel]
  refine (norm_add_le ..).trans ((add_le_add h₂ h₁).trans_eq ?_)
  calc
    _ = ε / D * D * |a| := by dsimp [D]; ring
    _ = _ := by rw [div_mul_cancel₀ _ hD.ne']
end Corner.Directional
