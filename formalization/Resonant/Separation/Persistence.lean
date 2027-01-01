module
public import Resonant.Separation.Shrink
public import Resonant.Separation.Identification

@[expose] public noncomputable section
namespace Corner.Separation
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ : ℝ}
open Directional Corner.Germ
variable {P W : ℝ}

lemma persists {S : Set ℝ} {G : ℝ → ℝ → Line} {r w : ℝ} (hs : IsCompact S)
    (hw : 0 < w) (hwr : w ≤ r)
    (ht : ∀ z ∈ S ×ˢ Icc (-r) r,
      Tendsto (fun u : ℝ × ℝ × ℝ => G u.1 u.2.1 u.2.2)
        (near (S ×ˢ Icc (-r) r) z) (𝓝 (G 0 z.1 z.2)))
    (he : ∀ t ∈ S, Edges (G 0 t) w) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ t ∈ S, Edges (G a t) w := by
  apply Directional.tube hs
  intro t hh
  have h (x : ℝ) (hx : |x| ≤ w) : Tendsto (fun z : ℝ × ℝ => G z.1 z.2 x)
      (near S t) (𝓝 (G 0 t x)) := by
    have hc : Tendsto (fun t => (t,x)) (𝓝[S] t) (𝓝[S ×ˢ Icc (-r) r] (t,x)) :=
      (continuous_id.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin
        (fun _ h => ⟨h,abs_le.mp (hx.trans hwr)⟩)
    exact (ht (t,x) ⟨hh,abs_le.mp (hx.trans hwr)⟩).comp
      (tendsto_fst.prodMk (hc.comp tendsto_snd))
  obtain ⟨hl,hu,x,hx,hxl,hxu⟩ := he t hh
  have h₁ := h (-w) (by simp [abs_of_pos hw])
  have h₂ := h w (abs_of_pos hw).le
  have h₃ := h x hx.le
  filter_upwards [h₁.eventually (lt_mem_nhds hl),h₂.eventually (lt_mem_nhds hu),
    h₃.eventually_lt h₁ hxl,
    h₃.eventually_lt h₂ hxu] with z h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,x,hx,h₃,h₄⟩

lemma graph_one (s : Paths B R L A₀ T p f) :
    One R (panel R p T) (fun i a => Function.uncurry ((f i).graph a).G) := by
  refine from_zero (panel_compact R p T) ?_ ?_
  · filter_upwards [s.slices] with i hi z hz
    exact ((hi.self_of_nhds _ hz.1).graph (abs_le.mpr hz.2)).2.2.2.2.1
  · obtain ⟨C,hc,h⟩ := s.bounds 0
    exact ⟨C,hc,h.mono fun _ hi => hi.2.2.2.2.2⟩
end Corner.Separation
