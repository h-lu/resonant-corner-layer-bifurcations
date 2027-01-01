module
public import Resonant.PathCalc.Inverse

@[expose] public noncomputable section
namespace Corner.PathCalc
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {T X Y Z : Type} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Y} {n m : ℕ}

variable {F : X × Y → Y} {x : X}

def problem (F : X × Y → Y) (p : X × Y) := (p.1,p.2-F p)

lemma nonsingular (hf : DifferentiableAt ℝ F (x,0))
    (hz : ∀ᶠ y in 𝓝 (0:Y), F (x,y) = 0) :
    (fderiv ℝ (problem F) (x,0)).IsInvertible := by
  let D := fderiv ℝ F (x,0)
  let L : X →L[ℝ] Y := D.comp (ContinuousLinearMap.inl ℝ X Y)
  have he : HasFDerivAt (problem F)
      ((ContinuousLinearMap.fst ℝ X Y).prod (ContinuousLinearMap.snd ℝ X Y - D)) (x,0) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub hf.hasFDerivAt)
  have hv (y : Y) : D (0,y) = 0 := by
    have hd := hf.hasFDerivAt.comp (f := fun z => (x,z)) (0:Y)
      ((hasFDerivAt_const (𝕜 := ℝ) x 0).prodMk (hasFDerivAt_id _))
    have hm : HasFDerivAt (fun _ : Y => (0:Y)) _ 0 :=
      hd.congr_of_eventuallyEq (hz.mono fun _ h => h.symm)
    have hu := hm.unique (hasFDerivAt_const (𝕜 := ℝ) 0 0)
    simpa [D] using DFunLike.congr_fun hu y
  refine ⟨(ContinuousLinearEquiv.refl ℝ X).skewProd (.refl ℝ Y) (-L),?_⟩
  rw [he.fderiv]
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  apply Prod.ext
  · rfl
  change v + -D (u,0) = v-D (u,v)
  have hu := D.map_add (u,0) (0,v)
  simp only [Prod.mk_add_mk,add_zero,zero_add,hv] at hu
  rw [hu,sub_eq_add_neg]

def closest (F : X × Y → Y) (x : X) (y : Y) : Prop :=
  F (x,y) = y ∧ ∀ z, F (x,z) = z → ‖y‖ ≤ ‖z‖

def small (F : X × Y → Y) (x : X) : Y :=
  if h : ∃ y, closest F x y then h.choose else 0

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ Y] in
lemma small_spec (h : ∃ y, closest F x y) : closest F x (small F x) := by
  rw [small,dite_eq_left h]
  exact h.choose_spec

end Corner.PathCalc
