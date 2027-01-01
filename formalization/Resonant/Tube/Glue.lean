module
public import Resonant.Tube.PatchFormula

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
lemma tube_union (d : Data N) (S D : Set (E N)) (I : Set ℝ) :
    d.tube (S ∪ D) I = d.tube S I ∪ d.tube D I := by
  ext x
  constructor
  · rintro ⟨y,hy,t,ht,rfl⟩
    exact hy.elim (fun h => Or.inl ⟨y,h,t,ht,rfl⟩) (fun h => Or.inr ⟨y,h,t,ht,rfl⟩)
  rintro (⟨y,hy,t,ht,rfl⟩|⟨y,hy,t,ht,rfl⟩)
  · exact ⟨y,Or.inl hy,t,ht,rfl⟩
  exact ⟨y,Or.inr hy,t,ht,rfl⟩

lemma tube_disjoint (T : Collar d) (ha : S ⊆ d.surface) (hb : D ⊆ d.surface)
    (ht : ∀ t ∈ I, |t| < T.R) (hd : Disjoint S D) :
    Disjoint (d.tube S I) (d.tube D I) := by
  apply disjoint_left.mpr
  rintro x ⟨y,hy,t,hi,rfl⟩ ⟨z,hz,s,hj,he⟩
  have hm : y = z := ((T.inverse _ (ha hy) _ (ht _ hi)).2.symm.trans
    (congrArg T.π he)).trans (T.inverse _ (hb hz) _ (ht _ hj)).2
  exact disjoint_left.mp hd hy (hm.symm ▸ hz)

lemma Formula.union (hd : Geometry d) (T : Collar d) (ha : S ⊆ d.surface)
    (hb : D ⊆ d.surface) (hm : MeasurableSet D) (hi : MeasurableSet I)
    (ht : ∀ t ∈ I, |t| < T.R) (h : Disjoint S D) (hs : Formula d S I g)
    (hd' : Formula d D I g) : Formula d (S ∪ D) I g := by
  unfold Formula at hs hd' ⊢
  rw [tube_union,lintegral_union (measurable_tube hd T hm hb hi ht)
    (tube_disjoint T ha hb ht h),lintegral_union hm h,hs,hd']

lemma Patch.finite_area {Φ : E (N-1) → E N} {Ψ : E N → E (N-1)} {W : Set (E (N-1))}
    (P : Patch d Φ Ψ W) : Corner.area N (Φ '' W) < ⊤ := by
  have he := P.area P.compact.measurableSet Subset.rfl (fun _ => 1)
  simp only [setLIntegral_one,mul_one] at he
  rw [he]
  have hc : ContinuousOn (fun ξ => (fderiv ℝ Φ ξ).normDet) W :=
    fun ξ hξ => (ContinuousLinearMap.continuous_normDet.continuousAt.comp
      ((P.reg _ hξ).continuousAt_fderiv one_ne_zero)).continuousWithinAt
  obtain ⟨C,hC⟩ := P.compact.exists_bound_of_continuousOn hc
  apply setLIntegral_lt_top_of_le_nnreal P.compact.measure_lt_top.ne
  exact ⟨C.toNNReal,fun ξ hξ => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC _ hξ))⟩


end Corner.Tube
