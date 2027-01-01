module
public import Resonant.Shore.Center

@[expose] public noncomputable section
namespace Corner.Sample
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside RefBuild Mobile Shore
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}


/-- Pointwise chain bound. Smooth representatives need only be given near
the evaluation points, with no assumption on a uniform extension radius. -/
lemma composition (hg : ContDiffAt ℝ ∞ g (f x)) (hf : ContDiffAt ℝ ∞ f x)
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨V,hv,hg'⟩ := hg.contDiffOn (show (n:ℕ∞ω) ≤ ∞ by simp) (by simp)
  obtain ⟨W,hw,hf'⟩ := hf.contDiffOn (show (n:ℕ∞ω) ≤ ∞ by simp) (by simp)
  have hy := mem_interior_iff_mem_nhds.mpr hv
  obtain ⟨U,hu,ho,hx⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hw (hf.continuousAt (isOpen_interior.mem_nhds hy)))
  have hm : MapsTo f U (interior V) := fun _ h => (hu h).2
  rw [← iteratedFDerivWithin_of_isOpen n ho hx]
  refine norm_iteratedFDerivWithin_comp_le (hg'.mono interior_subset)
    (hf'.mono (hu.trans inter_subset_left)) le_rfl isOpen_interior.uniqueDiffOn
    ho.uniqueDiffOn hm hx ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i isOpen_interior hy]
    exact hC i hi
  intro i hi hj
  rw [iteratedFDerivWithin_of_isOpen i ho hx]
  exact hD i hi hj

/-- Uniform bounds of all orders on an arbitrary collection of pointed maps. -/
structure Tame (a : ι → X) (F : ι → X → Y) : Prop where
  smooth : ∀ i, ContDiffAt ℝ ∞ (F i) (a i)
  bound : ∀ k, ∃ C > 0, ∀ i, ‖iteratedFDeriv ℝ k (F i) (a i)‖ ≤ C

namespace Tame

lemma value (h : Tame a F) : ∃ C > 0, ∀ i, ‖F i (a i)‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using h.bound 0

lemma orders (h : Tame a F) (k : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ i, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (F i) (a i)‖ ≤ C := by
  induction k with
  | zero =>
    obtain ⟨C,_,hc⟩ := h.bound 0
    exact ⟨max 1 C,le_max_left ..,fun i j hj => (Nat.eq_zero_of_le_zero hj) ▸
      (hc i).trans (le_max_right ..)⟩
  | succ k ih =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨D,_,hd⟩ := h.bound (k+1)
    refine ⟨max C D,hC.trans (le_max_left ..),fun i j hj => ?_⟩
    rcases hj.eq_or_lt with rfl|h'
    · exact (hd i).trans (le_max_right ..)
    exact (hc i _ (Nat.le_of_lt_succ h')).trans (le_max_left ..)

lemma powers (h : Tame a F) (k : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ i, ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j (F i) (a i)‖ ≤ C^j := by
  obtain ⟨C,hC,hc⟩ := h.orders k
  exact ⟨C,hC,fun i j hj hk => (hc i j hk).trans (le_self_pow₀ hC (by omega))⟩

lemma comp (hg : Tame (fun i => F i (a i)) G) (h : Tame a F) :
    Tame a (fun i => G i ∘ F i) := by
  refine ⟨fun i => (hg.smooth i).comp _ (h.smooth i), fun k => ?_⟩
  obtain ⟨C,hC,hc⟩ := hg.orders k
  obtain ⟨D,hD,hd⟩ := h.powers k
  exact ⟨k.factorial*C*D^k,by positivity,fun i =>
    composition (hg.smooth i) (h.smooth i) (hc i) (hd i)⟩

lemma pair (h : Tame a F) (h' : Tame a H) :
    Tame a (fun i z => (F i z,H i z)) := by
  refine ⟨fun i => (h.smooth i).prodMk (h'.smooth i),fun k => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.bound k
  obtain ⟨D,hD,hd⟩ := h'.bound k
  refine ⟨max C D,by positivity,fun i => ?_⟩
  rw [iteratedFDeriv_prodMk (h.smooth i) (h'.smooth i) (by simp)]
  let L := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin k => X) Y Z
  change ‖L (iteratedFDeriv ℝ k (F i) (a i),iteratedFDeriv ℝ k (H i) (a i))‖ ≤ _
  rw [L.norm_map,Prod.norm_def]
  exact max_le_max (hc i) (hd i)

lemma diff (h : Tame a F) : Tame a (fun i => fderiv ℝ (F i)) := by
  refine ⟨fun i => (h.smooth i).fderiv_right (by simp),fun k => ?_⟩
  simpa only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
    LinearIsometryEquiv.norm_map] using h.bound (k+1)

lemma reindex (h : Tame a F) (s : κ → ι) : Tame (a ∘ s) (F ∘ s) := by
  refine ⟨fun i => h.smooth _,fun k => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.bound k
  exact ⟨C,hC,fun i => hc _⟩

lemma congr {G : ι → X → Y} (h : Tame a F)
    (he : ∀ i, G i =ᶠ[𝓝 (a i)] F i) : Tame a G := by
  refine ⟨fun i => (h.smooth i).congr_of_eventuallyEq (he i),fun k => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.bound k
  exact ⟨C,hC,fun i => ((he i).iteratedFDeriv ℝ k).eq_of_nhds ▸ hc i⟩
end Tame


end Corner.Sample
