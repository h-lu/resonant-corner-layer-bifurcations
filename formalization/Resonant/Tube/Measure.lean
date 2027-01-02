module
public import Resonant.Tube.Jacobian
public import TauCeti.MeasureTheory.Function.AreaFormula.Integral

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

lemma measurable_box (hI : MeasurableSet I) (hW : MeasurableSet W) : MeasurableSet (box I W) :=
  (hI.prod hW).preimage (MeasurableEquiv.toLp 2 (ℝ × E n)).symm.measurable

lemma set_box (I : Set ℝ) (W : Set (E n)) (G : Model n → ℝ≥0∞) :
    ∫⁻ x in box I W, G x = ∫⁻ z in I ×ˢ W, G (WithLp.toLp 2 z) := by
  exact ((WithLp.volume_preserving_toLp ℝ (E n)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 (ℝ × E n)).measurableEmbedding G (box I W)).symm

lemma image_box (d : Data N) (Φ : E n → E N) (I : Set ℝ) (W : Set (E n)) :
    lift d Φ '' box I W = d.tube (Φ '' W) I := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,⟨v.snd,hv.2,rfl⟩,v.fst,hv.1,rfl⟩
  rintro ⟨_,⟨ξ,hξ,rfl⟩,t,ht,rfl⟩
  exact ⟨WithLp.toLp 2 (t,ξ),⟨ht,hξ⟩,rfl⟩

lemma measurable_pre {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set X} {B : Set Y} {f : X → Y} (ha : MeasurableSet A)
    (hf : ContinuousOn f A) (hb : MeasurableSet B) : MeasurableSet (A ∩ f ⁻¹' B) := by
  have hm := (MeasurableEmbedding.subtype_coe ha).measurableSet_image'
    (hf.domRestrict.measurable hb)
  convert hm using 1
  ext x
  exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,by rintro ⟨⟨y,hy⟩,hb,rfl⟩; exact ⟨hy,hb⟩⟩

lemma measurable_tube (hd : Geometry d) (T : Collar d) (hk : MeasurableSet K)
    (hs : K ⊆ d.surface) (hi : MeasurableSet I) (ht : ∀ t ∈ I, |t| < T.R) :
    MeasurableSet (d.tube K I) := by
  have he : d.tube K I = (region T ∩ T.π ⁻¹' K) ∩ (region T ∩ T.ρ ⁻¹' I) := by
    ext x
    constructor
    · rintro ⟨y,hy,t,h,rfl⟩
      have hm := atR_mem hd (hs hy) (ht _ h)
      obtain ⟨h₁,h₂⟩ := T.inverse _ (hs hy) _ (ht _ h)
      exact ⟨⟨hm,show T.π _ ∈ K by rwa [h₂]⟩,⟨hm,show T.ρ _ ∈ I by rwa [h₁]⟩⟩
    exact fun hx => ⟨_,hx.1.2,_,hx.2.2,(T.local_info _ hx.1.1).2.2.2.2.1⟩
  rw [he]
  have hr := (region_open T).measurableSet
  exact (measurable_pre hr (fun _ hx =>
    (T.local_info _ hx).2.2.1.continuousAt.continuousWithinAt) hk).inter
    (measurable_pre hr (fun _ hx => (T.local_info _ hx).2.1.continuousAt.continuousWithinAt) hi)


end Corner.Tube
