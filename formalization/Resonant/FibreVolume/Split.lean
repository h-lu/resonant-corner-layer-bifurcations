module
public import Resonant.FibreGauge.Field
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public noncomputable section
namespace Corner.FibreVolume
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}
open Rotation (ray dir)
variable {g : E (k+1+j) ≃ₗᵢ[ℝ] E (k+1+j)}
    {U Y : Family (k+1+j)} {u u' : Field (k+1+j)}
    {A : Data n} {f l : Field n} {a₀ b₀ : E n} {F : Set (E (k+1+j))}
open Rotation (big small pack)
variable {N : ℕ} {H : Field N} {δ : Data N} {b₁ : Field (k+1)} {b₂ : Field (k+1+j)}

def rotation (A : Axes N m n) : E N ≃ₗᵢ[ℝ] WithLp 2 (E m × E n) where
  toLinearEquiv := (A.split.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm).toLinearEquiv
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,A.norm x]
    rfl

lemma preserves (A : Axes N m n) : MeasurePreserving A.split :=
  (WithLp.volume_preserving_ofLp (E m) (E n)).comp (rotation A).measurePreserving

lemma fubini (A : Axes N m n) (hH : Integrable H) :
    (∫ x, H x) = ∫ u, ∫ v, H (A.join u v) := by
  let e := A.split.toHomeomorph.toMeasurableEquiv
  have he := MeasurePreserving.symm e (preserves A)
  have hi : Integrable (H ∘ e.symm) (volume.prod volume) :=
    (he.integrable_comp_emb e.symm.measurableEmbedding).mpr hH
  rw [← he.integral_comp e.symm.measurableEmbedding H]
  exact integral_prod _ hi

lemma line (F : E 1 → ℝ) : (∫ x, F x) = ∫ t : ℝ, F !₂[t] := by
  let e : E 1 ≃ᵐ ℝ := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ))
  have he : MeasurePreserving e :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (volume_preserving_piUnique _)
  rw [← he.symm.integral_comp e.symm.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with t
  congr 1
  ext i
  fin_cases i
  rfl

end Corner.FibreVolume
