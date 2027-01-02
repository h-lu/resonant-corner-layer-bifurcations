module
public import Resonant.ChartMeasure.Normalize
public import Resonant.Tube.Glue

@[expose] public noncomputable section
namespace Corner.ChartMeasure
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}
open TubeChart
variable {ε η L c₀ : ℝ} {x₀ y₀ : E N} {X₀ : Slot → E N}
open Mixed Away
variable {Z₀ : Type} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  {F : E N → Z₀} {f : ι → E N → Z₀} {b₀ : Bool}
open ChartDomain
variable {δ₂ : Data 2} {δ₃ : Data 3} {Y₂ : ℝ → ℝ → E 2} {Y₃ : ℝ → ℝ → E 3}
  {β₂ : Field 2} {β₃ : Field 3} {L₂ : Slot → E 2} {L₃ : Slot → E 3}
  {s₂ : E 2} {s₃ : E 3} {G : Field N}


open Locality

lemma split_domain (A : Assembly ν δ Γ U P₀ 𝓜 β) (ε : ℝ) :
    band δ Γ ε = ⋃ j, band δ (image (P₀ j)) ε := by
  ext x
  constructor
  · rintro ⟨y,hy,t,ht,rfl⟩
    rw [A.pieces.2.2] at hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨j,_,hj,t,ht,rfl⟩
  · intro hx
    obtain ⟨j,y,hy,t,ht,rfl⟩ := mem_iUnion.mp hx
    exact ⟨y,(A.sector j).contained hy,t,ht,rfl⟩

lemma split (A : Assembly ν δ Γ U P₀ 𝓜 β) (he : ε < δ.r₀)
    (hg : ContinuousOn G δ.closed) (hz : ∀ x ∈ δ.Ω, x ∉ band δ Γ ε → G x = 0) :
    (∫ x in δ.Ω, G x) = ∑ j, ∫ x in band δ (image (P₀ j)) ε, G x := by
  have hδ := A.geometry
  have hi : band δ Γ ε ⊆ δ.Ω := (band_sub le_rfl).trans (strip_domain hδ A.label he)
  have hh : (∫ x in band δ Γ ε, G x ∂volume.restrict δ.Ω) = ∫ x in δ.Ω, G x := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [ae_restrict_mem hδ.isOpen.measurableSet] with x hx
    exact hz _ hx
  rw [Measure.restrict_restrict_of_subset hi] at hh
  rw [← hh,split_domain A]
  obtain ⟨T⟩ := Outside.collar hδ
  apply integral_iUnion_fintype
  · exact fun j => (band_open hδ (A.sector j).label he).measurableSet
  · intro j k hj
    exact Corner.Tube.tube_disjoint T (A.sector j).surface (A.sector k).surface
      (fun _ h => (abs_lt.mpr h).trans (he.trans T.radius)) (A.pieces.2.1 hj)
  · intro j
    exact (hg.integrableOn_compact hδ.compact).mono_set
      (((band_sub le_rfl).trans (strip_domain hδ (A.sector j).label he)).trans subset_closure)

theorem piecewise (A : Assembly ν δ Γ U P₀ 𝓜 β) (he : ε < δ.r₀)
    (hw : ∀ j, Width δ (P₀ j) (𝓜 j) β ε) (hh : 0 < h)
    (hg : ContinuousOn G δ.closed) (hz : ∀ x ∈ δ.Ω, x ∉ band δ Γ ε → G x = 0) :
    density N h * (∫ x in δ.Ω, G x) =
      ∑ j, raw ε (pull δ (P₀ j) (𝓜 j) G) / (period^2 * h) := by
  rw [split A he hg hz,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => normalized (hw j) hh hg


end Corner.ChartMeasure
