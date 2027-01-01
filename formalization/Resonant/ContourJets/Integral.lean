module
public import Resonant.ContourJets.Complex
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

@[expose] public noncomputable section
namespace Corner.ContourJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {R : Regime ι} {a : ι → X} {F : ι → X → Y} {n k : ℕ} {b : Bool}
  {f g d : ι → X → ℝ} {ξ : ι → X → ℂ} {S : Scale} {T : ι → X → Op S}

open Variation
open scoped Real
attribute [local instance] Measure.Subtype.measureSpace

def Joint (G : X × ℝ → Y) (x : X) := ∀ θ ∈ angles, ∀ᶠ p in 𝓝 (x,θ), ContDiffAt ℝ ∞ G p

variable {G : X × ℝ → Y}

lemma Joint.smooth (h : Joint G x) :
    ContDiffAt ℝ ∞ (fun u => ∫ θ in angles, G (u,θ)) x :=
  PairContour.integralAt (fun θ he => (h θ he).self_of_nhds)

lemma Joint.read (h : Joint G x) (k : ℕ) :
    ContinuousOn (fun θ => iteratedFDeriv ℝ k (fun y => G (y,θ)) x) angles ∧
    iteratedFDeriv ℝ k (fun u => ∫ θ in angles, G (u,θ)) x =
      ∫ θ in angles, iteratedFDeriv ℝ k (fun y => G (y,θ)) x := by
  let V := interior {p | ContDiffAt ℝ ∞ G p}
  have ho : IsOpen V := isOpen_interior
  have hh : ({x} : Set X) ×ˢ angles ⊆ V := by
    rintro ⟨_,θ⟩ ⟨rfl,hθ⟩
    exact mem_interior_iff_mem_nhds.mpr (h θ hθ)
  obtain ⟨U,D,hu,_,ht,hD,he⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hh
  have hm : U ×ˢ angles ⊆ V := (Set.prod_mono_right hD).trans he
  have hf : ContDiffOn ℝ ∞ G V := fun p hp =>
    (show ContDiffAt ℝ ∞ G p from interior_subset hp).contDiffWithinAt
  refine ⟨(hf.continuousOn_iteratedFDeriv_partial ho (k := k) (by simp)).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hθ => hh ⟨rfl,hθ⟩),?_⟩
  have hi : Integrable (fun _ : Icc (0:ℝ) (2*π) => (1:ℝ)) volume :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
      (show IntegrableOn (fun _ : ℝ => (1:ℝ)) angles volume from continuous_const.integrableOn_Icc)
  let : IsFiniteMeasure (volume : Measure angles) :=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).mp hi
  simp_rw [← integral_subtype (show MeasurableSet angles from measurableSet_Icc)]
  apply TauCeti.iteratedFDeriv_integral_of_continuous_jets (f := fun t : angles => fun y =>
    G (y,t)) hu _ _ k (ht rfl)
  · intro t
    exact hf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hy => hm ⟨hy,t.2⟩)
  intro j
  exact (hf.continuousOn_iteratedFDeriv_partial ho (k := j) (by simp)).comp
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)).continuousOn
    (fun z hz => hm ⟨hz.2,z.1.2⟩)

lemma integrate {H : ι → X × ℝ → Y} (hs : ∀ᶠ i in R.l, Joint (H i) (a i))
    (he : ∀ θ : ι → ℝ, (∀ᶠ i in R.l, θ i ∈ angles) →
      Path R a b n (fun i x => H i (x,θ i))) :
    Path R a b n (fun i x => ∫ θ in angles, H i (x,θ)) := by
  apply Run.of_iterated (hs.mono fun _ h => h.smooth)
  intro k hk
  have ht : (0:ℝ) ∈ angles := left_mem_Icc.mpr (by positivity)
  have hp (i : ι) : ∃ t ∈ angles, Joint (H i) (a i) →
      ∀ θ ∈ angles, ‖iteratedFDeriv ℝ k (fun y => H i (y,θ)) (a i)‖ ≤
        ‖iteratedFDeriv ℝ k (fun y => H i (y,t)) (a i)‖ := by
    by_cases h : Joint (H i) (a i)
    · obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_,ht⟩ (h.read k).1.norm
      exact ⟨t,ht,fun _ _ hx => hm hx⟩
    exact ⟨0,ht,fun h' => (h h').elim⟩
  choose t ht' hm using hp
  have hc := (he t (Eventually.of_forall ht')).iterated k hk
  apply Cost.of_le ((Isolate.norm_cost hc).mul (Cost.const R (volume.real angles)))
  filter_upwards [hs] with i hi
  rw [(hi.read k).2,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) measureReal_nonneg)]
  exact norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top (hm i hi)

end Corner.ContourJets
