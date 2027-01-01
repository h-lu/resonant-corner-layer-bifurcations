module
public import Resonant.Directional.Restriction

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


variable {P : ι → ℝ → Family N}

lemma field_jets (hs : ∀ᶠ i in R.l, IsCompact (I i))
    (hr : ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ t ∈ I i, JointAt B (P i a) t)
    (hb : ∀ k, ∃ C > (0:ℝ), ∀ᶠ i in R.l, FirstJet (I i ×ˢ B.d.closed)
      (fun a => Function.uncurry (P i a)) k (C * R.h i^(-C))) :
    Jets R I id n (fun i a _ => sectionAt B (P i a)) := by
  refine ⟨hr.mono fun _ hi => hi.mono fun _ ha _ ht => (ha _ ht).smooth,fun k _ => ?_⟩
  have h := from_jet (R := R) (F := fun i a => Function.uncurry (P i a))
    (S := fun i => I i ×ˢ B.d.closed) (hs.mono fun _ hi => hi.prod B.ok.compact)
    (hr.mono fun _ hi y hy => hi.self_of_nhds _ hy.1 _ hy.2) (hb k) (1,0)
  apply h.sup hs
  · filter_upwards [hr] with i hi t ht
    have ho := (hi.self_of_nhds _ ht).smooth
    simp only [id_eq,iteratedDeriv_eq_iteratedFDeriv]
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) (X B) (fun _ => 1)).continuous.continuousAt.comp
      (ho.continuousAt_iteratedFDeriv (k := k) (by simp))).continuousWithinAt
  · filter_upwards [hr] with i hi
    filter_upwards [hi] with a ha t ht x
    exact (ha _ ht).eval k x
end Corner.Directional
