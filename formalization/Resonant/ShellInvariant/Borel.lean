module
public import Resonant.ShellInvariant.Splice

@[expose] public noncomputable section
namespace Corner.ShellInvariant
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}

open RefBuild NormalODE Outside
variable {O S K : Set (E N)} {Y : E N → Line} {ρ γ δ : Field N} {i j : ℕ}
  {W F : Coeff N} {T : Collar d} {P : Layout d}
variable {C : Collar ((shell N).mean p)} {B : Layout ((shell N).mean p)}

variable {F₀ : ℕ → Family N}

lemma select_fixed (hf : Controlled d d.closed expo F₀)
    (hn : ∀ i, ∀ h > 0, Neumann d (F₀ i h)) : ∃ θ : Line, ∃ a : ℕ → ℝ, RefBuild.Selected d F₀ (fun i => trim θ (a i) F₀ i) := by
  obtain ⟨θ,hθ⟩ := cut_exists one_pos
  choose a ha hb using shrink_term hf hn hθ
  refine ⟨θ,a,fun n => taper_on hθ _ _,?_,
    fun n h hh => (hb n h hh).1,fun n h hh => (hb n h hh).2⟩
  intro h hh
  have hu : Tendsto a atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (ha n).1.le) (fun n => (ha n).2.le)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hu.eventually (gt_mem_nhds (half_pos hh)))
  filter_upwards [eventually_ge_atTop m] with k hk
  filter_upwards [lt_mem_nhds (half_lt_self hh)] with t ht i hi
  have he : (0 : Family N) =ᶠ[𝓝 t] trim θ (a i) F₀ i :=
    taper_off hθ (ha i).1 (lt_trans (hm _ (hk.trans hi)) ht) _
  exact he.eq_of_nhds.symm

lemma sum_selected (G : ℕ → Family N) (hG : RefBuild.Selected d F₀ G) (hd : Geometry d) (hf : Controlled d d.closed expo F₀)
    (hn : ∀ i, ∀ h > 0, Neumann d (F₀ i h)) : Summed d F₀ (assemble F₀ G) := by
  have hb := ((hG.remainder hf 0).lower (by norm_num : (0:ℝ) ≤ (0:ℕ)+2)).add (hf 0).1
  rw [sub_add_cancel] at hb
  refine ⟨hG.neumann hf (hn 0),hb,hG.remainder hf,fun a => ?_⟩
  obtain ⟨l,hl⟩ := exists_nat_gt (a+1)
  have he := residual_change hd.compact hd.mean_smooth expo_pos.le le_rfl (hf l).1 hb
    (hG.remainder hf l)
  rw [← sub_add_cancel (Corner.residual d (assemble F₀ G)) (Corner.residual d (F₀ l))]
  exact (he.lower (by linarith)).add ((hf l).2.1.lower (by linarith))

lemma borel_fixed (hd : Geometry d) (hf : Controlled d d.closed expo F₀)
    (hn : ∀ i, ∀ h > 0, Neumann d (F₀ i h)) :
    ∃ u, Summed d F₀ u ∧ ∀ G : E N ≃ₗᵢ[ℝ] E N, ∀ K : Set (E N),
      (∀ i h, Fixed G K (F₀ i h)) → ∀ h, Fixed G K (u h) := by
  obtain ⟨θ,a,hG⟩ := select_fixed hf hn
  refine ⟨_,sum_selected _ hG hd hf hn,fun G K hF h x hx => ?_⟩
  simp only [assemble,hF 0 h x hx]
  congr 1
  apply tsum_congr
  intro i
  simp only [trim,taper,Pi.mul_apply,Pi.sub_apply,hF _ h x hx]

end Corner.ShellInvariant
