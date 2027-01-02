module
public import Resonant.OneSided.Limit
public import Resonant.Concentration.Tangent

@[expose] public noncomputable section
namespace Corner.OneSided
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {x y z w : E N} {D : Set (E N)} {f g φ : Field N}
  {i j n M : ℕ} {a b c h r s t R C ε : ℝ} {v : Normal} {U : Family N}
  {ι : Type} {l : Filter ι} {𝓕 : Ultrafilter ι} {e H : ι → ℝ}
  {b₀ X : ι → E N} {ψ : ι → Field N}


open Zoom Concentration
lemma positive (P : View l d b₀ H y) (hd : Geometry d) (hD : Label d D) (hy : y ∈ D)
    (hs : 0 < s) (hr : 0 < r)
    (hX : Tendsto X l (𝓝 (s • d.normal y))) :
    ∀ᶠ i in l, b₀ i + H i • X i ∈ d.Ω ∩ d.tube D (Ioo 0 r) := by
  obtain ⟨T⟩ := collar hd
  have hi := T.local_info _ (T.near hd P.base).self_of_nhds
  obtain ⟨K,S,hS,hK⟩ := (hi.2.1.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  have hρ := hi.2.1.continuousAt.tendsto.comp (P.moved hX)
  have hπ := hi.2.2.1.continuousAt.tendsto.comp (P.moved hX)
  rw [(T.base hd P.base).1] at hρ
  rw [(T.base hd P.base).2] at hπ
  have hn := (P.normal hd).const_smul s
  have h₁ : Tendsto (fun i => (K:ℝ) * ‖X i - s • d.normal (b₀ i)‖) l (𝓝 0) := by
    simpa using (hX.sub hn).norm.const_mul (K:ℝ)
  have h₂ : Tendsto (fun i => |H i * s|) l (𝓝 0) := by simpa using (P.zero.mul_const s).abs
  filter_upwards [P.center,P.pos,(P.moved hX).eventually (T.near hd P.base),
    hπ.eventually (same_component hd P.base),hρ.eventually (gt_mem_nhds hr),
    (P.moved hX).eventually (eventually_mem_set.mpr hS),
    (P.moved hn).eventually (eventually_mem_set.mpr hS),
    h₁.eventually (gt_mem_nhds hs),h₂.eventually (gt_mem_nhds (T.pos hd))]
    with i hc hp h₀ hm h₃ h₄ h₅ h₆ h₇
  have hg := T.local_info _ h₀
  refine ⟨hg.1,_,hD.2 y hy (hm hg.2.2.2.1),_,⟨?_,h₃⟩,hg.2.2.2.2.1⟩
  have h := hK.dist_le_mul _ h₄ _ h₅
  have he : b₀ i + H i • s • d.normal (b₀ i) = d.atR (b₀ i) (H i*s) :=
    by rw [Data.atR,mul_smul]
  rw [Real.dist_eq,he,(T.inverse _ hc _ h₇).1,← he,dist_eq_norm,add_sub_add_left_eq_sub,
    ← smul_sub,norm_smul,Real.norm_of_nonneg hp.le,mul_left_comm] at h
  dsimp only [Function.comp_apply]
  linarith only [(abs_lt.mp (h.trans_lt (mul_lt_mul_of_pos_left h₆ hp))).1]

open Zoom Concentration
namespace Focus
variable (P : Focus 𝓕 d v D U b₀ X H e ψ y w)
include P
lemma sided (hs : 0 < s) (hr : 0 < r) :
    ∀ᶠ p in (𝓕 : Filter ι) ×ˢ 𝓝 (s • d.normal y),
      position b₀ H p ∈ d.Ω ∩ d.tube D (Ioo 0 r) := by
  have h : View ((𝓕 : Filter ι) ×ˢ 𝓝 (s • d.normal y)) d (b₀ ∘ Prod.fst) (H ∘ Prod.fst) y :=
    ⟨tendsto_fst.eventually P.view.center,P.view.tend.comp tendsto_fst,
      P.view.base,P.view.small.comp tendsto_fst⟩
  exact positive h P.geom P.label P.site hs hr tendsto_snd

end Focus

end Corner.OneSided
