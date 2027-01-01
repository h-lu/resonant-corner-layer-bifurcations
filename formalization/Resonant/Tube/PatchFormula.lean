module
public import Resonant.Tube.Split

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

def Formula (d : Data N) (K : Set (E N)) (I : Set ℝ) (g : E N → ℝ≥0∞) :=
  (∫⁻ x in d.tube K I, g x) = ∫⁻ y in K, (∫⁻ t in I, density d g y t) ∂area N

lemma Patch.cont (P : Patch d Φ Ψ W) : ContinuousOn Φ W :=
  fun _ hx => (P.surface _ hx).reg.continuousAt.continuousWithinAt

lemma Patch.covered (P : Patch d Φ Ψ W) (hk : MeasurableSet K) (h : K ⊆ Φ '' W) :
    ∃ V ⊆ W, MeasurableSet V ∧ K = Φ '' V := by
  refine ⟨_,inter_subset_left,measurable_pre P.compact.measurableSet P.cont hk,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨ξ,hξ,rfl⟩ := h hx
    exact ⟨ξ,⟨hξ,hx⟩,rfl⟩
  rintro ⟨ξ,hξ,rfl⟩
  exact hξ.2

lemma Patch.area {Φ : E (N-1) → E N} {Ψ : E N → E (N-1)} {V W : Set (E (N-1))}
    (P : Patch d Φ Ψ W) (hv : MeasurableSet V) (hs : V ⊆ W) (g : E N → ℝ≥0∞) :
    (∫⁻ y in Φ '' V, g y ∂area N) =
      ∫⁻ ξ in V, ENNReal.ofReal (fderiv ℝ Φ ξ).normDet * g (Φ ξ) := by
  rw [Diameter.area_eq]
  have he := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul hv
    (fun _ hx => (P.surface _ (hs hx)).reg) (fun _ hx => P.inj_diff (hs hx)) (P.inj.mono hs) g
  rwa [show Module.finrank ℝ (E (N-1)) = N-1 by simp [E]] at he

lemma Patch.formula {Φ : E (N-1) → E N} {Ψ : E N → E (N-1)} {W : Set (E (N-1))}
    (P : Patch d Φ Ψ W) (hd : Geometry d) (T : Collar d)
    (hk : MeasurableSet K) (h : K ⊆ Φ '' W)
    (hi : MeasurableSet I) (ht : ∀ t ∈ I, |t| < T.R) (hg : Measurable g) :
    Formula d K I g := by
  obtain ⟨V,hs,hv,rfl⟩ := P.covered hk h
  have hn := (ranks hd.nontrivialDim).symm
  have he : InjOn (lift d Φ) (box I V) :=
    fun _ h _ h' => P.lift_inj T ht ⟨h.1,hs h.2⟩ ⟨h'.1,hs h'.2⟩
  have hl := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul (measurable_box hi hv)
    (fun v hx => (P.surface _ (hs hx.2)).lift_diff (v := v) hd)
    (fun v hx => P.lift_inj_diff (v := v) hd T (hs hx.2) (ht _ hx.1)) he g
  rw [hn,InnerProductSpace.euclideanHausdorffMeasure_eq_volume,image_box] at hl
  rw [Formula,hl,P.area hv hs]
  exact transfer hd T hg (fun _ hx => P.surface _ (hs hx)) hv hi ht hn


end Corner.Tube
