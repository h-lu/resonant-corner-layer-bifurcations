module
public import Resonant.Tube.Glue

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
private def Good (d : Data N) (T : Collar d) (S : Set (E N)) :=
  ∃ K, MeasurableSet K ∧ S ⊆ K ∧ K ⊆ d.surface ∧ area N K < ⊤ ∧
    ∀ D, MeasurableSet D → D ⊆ K → ∀ I, MeasurableSet I →
      (∀ t ∈ I, |t| < T.R) → ∀ g, Measurable g → Formula d D I g

private lemma glue (hd : Geometry d) (hs : Good d T S) (hd' : Good d T D) :
    Good d T (S ∪ D) := by
  obtain ⟨K,hk,h₁,h₂,h₃,h₄⟩ := hs
  obtain ⟨L,hl,h₅,h₆,h₇,h₈⟩ := hd'
  refine ⟨K ∪ L,hk.union hl,union_subset_union h₁ h₅,union_subset h₂ h₆,
    (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h₃,h₇⟩),?_⟩
  intro B hb h I hi ht g hg
  have hsub : B \ K ⊆ L := fun _ hx => (h hx.1).resolve_left hx.2
  have hu := Formula.union hd T (inter_subset_right (s := B) |>.trans h₂)
    (hsub.trans h₆) (hb.diff hk) hi ht (disjoint_left.mpr fun _ h₉ h₁₀ => h₁₀.2 h₉.2)
    (h₄ _ (hb.inter hk) inter_subset_right _ hi ht _ hg)
    (h₈ _ (hb.diff hk) hsub _ hi ht _ hg)
  rwa [inter_union_sdiff] at hu

private lemma good (hd : Geometry d) (T : Collar d) : Good d T d.surface := by
  refine hd.surface_compact.induction_on (p := Good d T) ?_ ?_
    (fun _ _ => glue hd) ?_
  · refine ⟨∅,MeasurableSet.empty,Subset.rfl,empty_subset _,by simp,?_⟩
    intro D _ hs I _ _ g _
    rw [subset_empty_iff.mp hs]
    simp [Formula,Data.tube]
  · rintro S D hs ⟨K,hk,hk',h⟩
    exact ⟨K,hk,hs.trans hk',h⟩
  intro y hy
  obtain ⟨Φ,Ψ,W,P,h⟩ := patch hd hy
  refine ⟨Φ '' W,eventually_nhdsWithin_iff.mpr h,Φ '' W,
    (P.compact.image_of_continuousOn P.cont).measurableSet,Subset.rfl,?_,P.finite_area,?_⟩
  · rintro _ ⟨ξ,hξ,rfl⟩
    exact (P.surface _ hξ).mem
  exact fun _ hk hs _ hi ht _ hg => P.formula hd T hk hs hi ht hg

theorem area_finite (hd : Geometry d) : area N d.surface < ⊤ := by
  obtain ⟨T⟩ := collar hd
  obtain ⟨_,_,h,_,hf,_⟩ := good hd T
  exact (measure_mono h).trans_lt hf

theorem lintegral (hd : Geometry d) (T : Collar d) (hk : MeasurableSet K)
    (hs : K ⊆ d.surface) (hi : MeasurableSet I) (ht : ∀ t ∈ I, |t| < T.R)
    (hg : Measurable g) :
    (∫⁻ x in d.tube K I, g x) = ∫⁻ y in K, (∫⁻ t in I, density d g y t) ∂area N := by
  obtain ⟨_,_,h,_,_,hf⟩ := good hd T
  exact hf K hk (hs.trans h) I hi ht g hg


end Corner.Tube
