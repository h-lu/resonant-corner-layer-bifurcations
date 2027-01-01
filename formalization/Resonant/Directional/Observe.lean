module
public import Resonant.Directional.Analytic

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away RankOne
variable {ι X Y Z W : Type} [TopologicalSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {R : Regime ι} {D : ι → Set X} {τ : X → ℝ} {n k : ℕ}
  {f g : ι → ℝ → X → ℝ → Y} {u : ι → ℝ → X → ℝ → Z}


lemma along {F : Y → Z} {γ : ℝ → Y} {v : Y} {t : ℝ}
    (hc : ∀ t, HasDerivAt γ v t) (hk : ContDiffAt ℝ (k:ℕ∞ω) F (γ t)) :
    iteratedDeriv k (fun s => F (γ s)) t =
      iteratedFDeriv ℝ k F (γ t) (fun _ => v) := by
  induction k generalizing t with
  | zero => rw [iteratedDeriv_zero,iteratedFDeriv_zero_apply]
  | succ k ih =>
    have hh := hk.of_le (show (k:ℕ∞ω) ≤ ↑(k+1) by simp)
    have hd := hk.differentiableAt_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_succ_self k)
    have he : iteratedDeriv k (fun s => F (γ s)) =ᶠ[𝓝 t]
        (fun s => iteratedFDeriv ℝ k F (γ s) (fun _ => v)) :=
      ((hc t).continuousAt.eventually (hh.eventually (by simp))).mono fun _ hu => ih hu
    rw [iteratedDeriv_succ,he.deriv_eq,iteratedFDeriv_succ_apply_left]
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Y) Z (fun _ => v)).hasFDerivAt.comp_hasDerivAt _
      (hd.hasFDerivAt.comp_hasDerivAt t (hc t))).deriv

variable {S : ι → Set Y} {F : ι → ℝ → Y → Z}
lemma from_jet (hs : ∀ᶠ i in R.l, IsCompact (S i))
    (hr : ∀ᶠ i in R.l, ∀ y ∈ S i, ContDiffAt ℝ ∞ (F i 0) y)
    (hb : ∃ C > (0 : ℝ), ∀ᶠ i in R.l, FirstJet (S i) (F i) k (C * R.h i^(-C))) (v : Y) :
    One R S (fun i a y => iteratedFDeriv ℝ k (F i a) y (fun _ => v)) := by
  obtain ⟨C,hC,hb⟩ := hb
  have hc : ∀ᶠ i in R.l, ContinuousOn (iteratedFDeriv ℝ k (F i 0)) (S i) :=
    hr.mono fun _ hi _ hy => ((hi _ hy).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  exact (One.of_first (f := fun i a => iteratedFDeriv ℝ k (F i a)) hs hc hC hb).clm
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Y) Z (fun _ => v))

lemma of_jets {I : ι → Set ℝ} {F : ι → ℝ → ℝ → Z}
    (hs : ∀ᶠ i in R.l, IsCompact (I i))
    (hr : ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ t ∈ I i, ContDiffAt ℝ ∞ (F i a) t)
    (hb : ∀ k, ∃ C > (0 : ℝ), ∀ᶠ i in R.l, FirstJet (I i) (F i) k (C * R.h i^(-C))) :
    Jets R I id n (fun i a _ => F i a) := by
  refine ⟨hr,fun k _ => ?_⟩
  simp only [id_eq,iteratedDeriv_eq_iteratedFDeriv]
  exact from_jet hs (hr.mono fun _ hi => hi.self_of_nhds) (hb k) 1

lemma from_zero (hs : ∀ᶠ i in R.l, IsCompact (S i))
    (hr : ∀ᶠ i in R.l, ∀ y ∈ S i, ContDiffAt ℝ ∞ (F i 0) y)
    (hb : ∃ C > (0 : ℝ), ∀ᶠ i in R.l, FirstJet (S i) (F i) 0 (C * R.h i^(-C))) :
    One R S F := by
  simpa only [iteratedFDeriv_zero_apply] using from_jet hs hr hb 0
end Corner.Directional
