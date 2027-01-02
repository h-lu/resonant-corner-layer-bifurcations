module
public import Resonant.Tube.Formula

@[expose] public noncomputable section
namespace Corner.Tube
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N n : ℕ} {d : Data N} {x y z u e : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {I : Set ℝ} {ξ η : E n} {A : E n →ₗ[ℝ] E N}
  {Φ : E n → E N} {v : Model n}
open RefBuild
variable {Ψ : E N → E n} {W : Set (E n)}
variable {g : E N → ℝ≥0∞} {V : Set (E n)}
variable {f : Field N}
lemma finite (hd : Geometry d) (hs : K ⊆ d.surface) :
    IsFiniteMeasure ((area N).restrict K) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hs).trans_lt (area_finite hd)⟩

lemma compact_image (hd : Geometry d) (hk : IsCompact K) (hs : K ⊆ d.surface)
    (hi : IsCompact I) : IsCompact (d.tube K I) := by
  have he : d.tube K I = (fun p : E N × ℝ => d.atR p.1 p.2) '' (K ×ˢ I) := by
    ext
    constructor
    · rintro ⟨y,hy,t,ht,rfl⟩
      exact ⟨(y,t),⟨hy,ht⟩,rfl⟩
    rintro ⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩
    exact ⟨y,hy,t,ht,rfl⟩
  rw [he]
  exact (hk.prod hi).image_of_continuousOn fun p hp =>
    (atR_smooth hd (hs hp.1) p.2).continuousAt.continuousWithinAt

lemma indicator_meas {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Zero Y]
    {A : Set X} {u : X → Y} (ha : MeasurableSet A) (hf : ContinuousOn u A) :
    Measurable (A.indicator u) := by
  intro B hb
  have he : A.indicator u ⁻¹' B =
      (A ∩ u ⁻¹' B) ∪ (Aᶜ ∩ (fun _ => (0 : Y)) ⁻¹' B) := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [he]
  exact (measurable_pre ha hf hb).union (ha.compl.inter (measurable_const hb))

def weighted (d : Data N) (f : Field N) (z : E N × ℝ) :=
  jac d z.1 z.2 * f (d.atR z.1 z.2)

lemma weighted_cont (hd : Geometry d) (hs : K ⊆ d.surface)
    (hf : ContinuousOn f (d.tube K I)) : ContinuousOn (weighted d f) (K ×ˢ I) := by
  have hu : ContinuousOn (fun z : E N × ℝ => d.atR z.1 z.2) (K ×ˢ I) :=
    fun z hz => (atR_smooth hd (hs hz.1) z.2).continuousAt.continuousWithinAt
  exact ContinuousOn.mul
    (fun z hz => (jac_contAt hd (hs hz.1) z.2).continuousWithinAt)
    (hf.comp hu fun z hz => ⟨_,hz.1,_,hz.2,rfl⟩)

lemma integrable_prod_on (hd : Geometry d) (hk : IsCompact K) (hs : K ⊆ d.surface)
    (hi : IsCompact I) {F : E N × ℝ → ℝ} (hf : ContinuousOn F (K ×ˢ I)) :
    Integrable F (((area N).restrict K).prod (volume.restrict I)) := by
  have := finite hd hs
  have h : IntegrableOn F (K ×ˢ I) (((area N).restrict K).prod volume) :=
    hf.integrableOn_compact (hk.prod hi)
  rwa [IntegrableOn,← Measure.prod_restrict,Measure.restrict_restrict_of_subset Subset.rfl] at h


end Corner.Tube
