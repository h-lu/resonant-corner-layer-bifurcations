module
public import Resonant.Mobile.Fixed

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {X Y Z ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {l : Filter ι} {x : X} {p : ι → X} {u : X → Y} {f : ι → X → Y}
  {v : Y → Z} {g : ι → Y → Z} {n k : ℕ}

/-- Convergence of ambient jets, including order zero, at moving base points. -/
structure Tracks (l : Filter ι) (p : ι → X) (x : X) (n : ℕ)
    (f : ι → X → Y) (u : X → Y) : Prop where
  here : ContDiffAt ℝ ∞ u x
  there : ∀ᶠ i in l, ContDiffAt ℝ ∞ (f i) (p i)
  atOrder : ∀ j ≤ n, Tendsto (fun i => iteratedFDeriv ℝ j (f i) (p i)) l
    (𝓝 (iteratedFDeriv ℝ j u x))

namespace Tracks

lemma fixed (h : ContDiffAt ℝ ∞ u x) (hp : Tendsto p l (𝓝 x))
    (n : ℕ) (hf : ∀ᶠ i in l, ContDiffAt ℝ ∞ u (p i)) : Tracks l p x n (fun _ => u) u :=
  ⟨h,hf,fun _ _ => (h.continuousAt_iteratedFDeriv (by simp)).tendsto.comp hp⟩

lemma down (h : Tracks l p x n f u) (hk : k ≤ n) : Tracks l p x k f u :=
  ⟨h.here,h.there,fun _ hj => h.atOrder _ (hj.trans hk)⟩

lemma value (h : Tracks l p x n f u) : Tendsto (fun i => f i (p i)) l (𝓝 (u x)) := by
  have h₀ := h.atOrder 0 (Nat.zero_le _)
  exact (continuousMultilinearCurryFin0 ℝ X Y).continuous.continuousAt.tendsto.comp h₀

lemma diff (h : Tracks l p x (n+1) f u) :
    Tracks l p x n (fun i => fderiv ℝ (f i)) (fderiv ℝ u) := by
  refine ⟨h.here.fderiv_right (by simp),h.there.mono fun _ hi => hi.fderiv_right (by simp),?_⟩
  intro j hj
  have ht := (continuousMultilinearCurryRightEquiv' ℝ j X Y).continuous.continuousAt.tendsto.comp
    (h.atOrder (j+1) (Nat.succ_le_succ hj))
  simpa only [iteratedFDeriv_succ_eq_comp_right,Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using ht

lemma comp (hg : Tracks l (fun i => f i (p i)) (u x) n g v)
    (hf : Tracks l p x n f u) : Tracks l p x n (fun i => g i ∘ f i) (v ∘ u) := by
  refine ⟨hg.here.comp x hf.here,(hg.there.and hf.there).mono fun _ hi => hi.1.comp _ hi.2,?_⟩
  intro j hj
  rw [iteratedFDeriv_comp hg.here hf.here (by simp)]
  refine Tendsto.congr' (f₁ := fun i =>
    (ftaylorSeries ℝ (g i) (f i (p i))).taylorComp (ftaylorSeries ℝ (f i) (p i)) j)
    ((hg.there.and hf.there).mono fun _ hi =>
      (iteratedFDeriv_comp hi.1 hi.2 (by simp)).symm) ?_
  apply tendsto_finsetSum _ (fun c _ => ?_)
  let B := c.compAlongOrderedFinpartitionL ℝ X Y Z
  exact B.continuous_uncurry_of_multilinear.continuousAt.tendsto.comp
    ((hg.atOrder _ (c.length_le.trans hj)).prodMk_nhds
      (tendsto_pi_nhds.mpr fun t => hf.atOrder _ ((c.partSize_le t).trans hj)))

end Tracks

lemma Tracks.succ (h : Tracks l p x n f u)
    (hd : Tracks l p x n (fun i => fderiv ℝ (f i)) (fderiv ℝ u)) :
    Tracks l p x (n+1) f u := by
  refine ⟨h.here,h.there,?_⟩
  rintro (_|j) hj
  · exact h.atOrder 0 (by omega)
  simp only [iteratedFDeriv_succ_eq_comp_right]
  exact (continuousMultilinearCurryRightEquiv' ℝ j X Y).symm.continuous.continuousAt.tendsto.comp
    (hd.atOrder j (by omega))

lemma Tracks.change {f' : ι → X → Y} {u' : X → Y} (h : Tracks l p x n f u)
    (he : ∀ᶠ i in l, f' i =ᶠ[𝓝 (p i)] f i) (hu : u' =ᶠ[𝓝 x] u) :
    Tracks l p x n f' u' := by
  refine ⟨h.here.congr_of_eventuallyEq hu,
    (h.there.and he).mono fun _ hi => hi.1.congr_of_eventuallyEq hi.2,fun j hj => ?_⟩
  rw [(hu.iteratedFDeriv ℝ j).eq_of_nhds]
  exact (h.atOrder j hj).congr' (he.mono fun _ hi => (hi.iteratedFDeriv ℝ j).eq_of_nhds.symm)

lemma Tracks.near (hp : Tendsto p l (𝓝 x)) (h : ContDiffAt ℝ ∞ u x)
    (hs : ∀ᶠ i in l, ContDiffAt ℝ ∞ u (p i) ∧ ContDiffAt ℝ ∞ (f i) (p i))
    (he : ∀ j ≤ n, ∀ ε > 0, ∀ᶠ i in l, ‖iteratedFDeriv ℝ j (f i - u) (p i)‖ < ε) :
    Tracks l p x n f u := by
  refine ⟨h,hs.mono fun _ hi => hi.2,fun j hj => ?_⟩
  have hz : Tendsto (fun i => iteratedFDeriv ℝ j (f i - u) (p i)) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (Metric.tendsto_nhds.mpr fun ε hε => by
      simpa using he j hj ε hε)
  have ht := (h.continuousAt_iteratedFDeriv (k := j) (by simp)).tendsto.comp hp
  have h' := hz.add ht
  rw [zero_add] at h'
  apply h'.congr'
  filter_upwards [hs] with i hi
  simp only [Function.comp_apply,iteratedFDeriv_sub_apply (hi.2.of_le (by simp))
    (hi.1.of_le (by simp)),sub_add_cancel]

end Corner.Mobile
