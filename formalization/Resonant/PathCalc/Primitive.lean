module
public import Resonant.PathCalc.Derivative

@[expose] public noncomputable section
namespace Corner.PathCalc
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {T X Y Z : Type} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Y} {n m : ℕ}

abbrev Arc (X : Type) [TopologicalSpace X] := C(unitInterval,X)

def path (u : Arc X) (r : ℝ) := u (projIcc 0 1 zero_le_one r)

omit [NormedSpace ℝ X] in
lemma path_cont (u : Arc X) : Continuous (path u) := u.continuous.comp continuous_projIcc

omit [NormedSpace ℝ X] in
lemma on_interval (u : Arc X) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    path u r = u ⟨r,hr⟩ := by rw [path,projIcc_of_mem zero_le_one hr]

variable [CompleteSpace X]

lemma primitive_d (u : Arc X) (t : ℝ) :
    HasDerivAt (fun r => ∫ s in (0:ℝ)..r, path u s) (path u t) t :=
  intervalIntegral.integral_hasDerivAt_right ((path_cont u).intervalIntegrable _ _)
    ((path_cont u).stronglyMeasurableAtFilter _ _) (path_cont u).continuousAt

def primitive (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    Arc X →L[ℝ] Arc X := by
  let L : Arc X →ₗ[ℝ] Arc X :=
    { toFun := fun u => ⟨fun t => ∫ s in (0:ℝ)..(t:ℝ), path u s,
        (show Continuous (fun r => ∫ s in (0:ℝ)..r, path u s) from
          continuous_iff_continuousAt.mpr fun r => (primitive_d u r).continuousAt).comp
            continuous_subtype_val⟩
      map_add' := fun u v => by
        ext t
        exact intervalIntegral.integral_add ((path_cont u).intervalIntegrable _ _)
          ((path_cont v).intervalIntegrable _ _)
      map_smul' := fun c u => by
        ext t
        exact intervalIntegral.integral_smul c _ }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Arc X) (F := Arc X)
    L 1 fun u => ?_
  rw [one_mul]
  refine ((L u).norm_le (norm_nonneg u)).mpr fun t => ?_
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := (t:ℝ)) (f := path u) (C := ‖u‖) fun r _ => u.norm_coe_le_norm _
  rw [sub_zero,abs_of_nonneg t.2.1] at hn
  exact hn.trans (mul_le_of_le_one_right (norm_nonneg u) t.2.2)

lemma primitive_apply (u : Arc X) (r : unitInterval) :
    primitive X u r = ∫ s in (0:ℝ)..(r:ℝ), path u s := rfl

@[simp] lemma primitive_zero (u : Arc X) : primitive X u 0 = 0 := by
  rw [primitive_apply]; simp

lemma time {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (u : Arc X) :
    HasDerivAt (path (primitive X u)) (path u t) t := by
  apply (primitive_d u t).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  rw [on_interval _ (Ioo_subset_Icc_self hr),primitive_apply]

end Corner.PathCalc
