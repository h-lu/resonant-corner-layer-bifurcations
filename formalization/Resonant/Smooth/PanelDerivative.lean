module
public import Resonant.Smooth.PanelAlgebra
public import Mathlib.Analysis.Calculus.FDeriv.Partial

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
open Corner Folds Nonlinear
set_option autoImplicit false
set_option maxHeartbeats 360000
variable {N n : ℕ} {P : Base N} {x a e : E N}
variable {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {I : Opens Y} {t : Y} {u v : Y → X P} {L : A →L[ℝ] X P}

omit [FiniteDimensional ℝ Y] in
def jointY (u : Y → X P) (y : Y × E N) := extn (u y.1) y.2

omit [FiniteDimensional ℝ Y] [NormedSpace ℝ Y] in
lemma jointY_cont (hu : ContinuousOn u (I : Set Y)) :
    ContinuousOn (jointY u) ((I : Set Y) ×ˢ P.d.closed) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let D := (I : Set Y) ×ˢ P.d.closed
  let a := fun p : D => (⟨p.val.1,p.property.1⟩ : (I : Set Y))
  let b := fun p : D => (⟨p.val.2,p.property.2⟩ : P.d.closed)
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have h := ((continuousOn_iff_continuous_domRestrict.mp hu).comp ha).eval hb
  exact h.congr fun p => (extn_eq _ p.property.2).symm


def atVal (P : Base N) (x : E N) : X P →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w => extn w x
      map_add' := fun v w => by rw [ext_add,Pi.add_apply]
      map_smul' := fun c w => by rw [ext_smul,Pi.smul_apply]; rfl }
    1 (fun _ => by rw [one_mul]; exact extn_norm ..)

def front (u : Y → X P) (t : Y) (x : E N) : Y →L[ℝ] ℝ :=
  (atVal P x).comp (fderiv ℝ u t)

def back (p : Fin N → Y → X P) (t : Y) (x : E N) := atForm (fun i => p i t) x

def jointYD (u : Y → X P) (p : Fin N → Y → X P) (y : Y × E N) :=
  (front u y.1 y.2).coprod (back p y.1 y.2)

lemma jointY_deriv {p : Fin N → Y → X P}
    (hu : ContDiffOn ℝ ∞ u (I : Set Y)) (hp : ∀ i, ContDiffOn ℝ ∞ (p i) (I : Set Y))
    (hg : ∀ t ∈ I, Grad (u t) (fun i => p i t)) (ht : t ∈ I) (hx : x ∈ P.d.Ω) :
    HasFDerivAt (jointY u) (jointYD u p (t,x)) (t,x) := by
  let D := (I : Set Y) ×ˢ P.d.closed
  have hI := (I.isOpen.prod P.ok.isOpen).mem_nhds
    (show (t,x) ∈ (I : Set Y) ×ˢ P.d.Ω from ⟨ht,hx⟩)
  have hd : D ∈ 𝓝 (t,x) := mem_of_superset hI (fun _ h => ⟨h.1,subset_closure h.2⟩)
  have hh := (contDiffOn_succ_iff_fderiv_of_isOpen (n := ∞) I.isOpen).mp
    (show ContDiffOn ℝ (∞+1) u (I : Set Y) by simpa)
  refine (hasStrictFDerivAt_uncurry_coprod (f := fun t x => extn (u t) x)
    (f₁ := front u) (f₂ := back p) ?_ ?_ ?_ ?_).hasFDerivAt
  · filter_upwards [hI] with z hz
    exact (atVal P z.2).hasFDerivAt.comp z.1
      (hh.1.differentiableAt (I.isOpen.mem_nhds hz.1)).hasFDerivAt
  · filter_upwards [hI] with z hz
    exact (hg _ hz.1).has hz.2
  · refine ContinuousOn.continuousAt (s := D) ?_ hd
    rw [← contDiffOn_zero (𝕜 := ℝ),contDiffOn_clm_apply]
    intro a
    rw [contDiffOn_zero]
    exact jointY_cont (contDiffOn_clm_apply.mp hh.2.2 a).continuousOn
  · refine ContinuousOn.continuousAt (s := D) ?_ hd
    rw [← contDiffOn_zero (𝕜 := ℝ),contDiffOn_clm_apply]
    intro a
    rw [contDiffOn_zero]
    have h (i : Fin N) : ContinuousOn (fun y => jointY (p i) y * a i) D :=
      (jointY_cont (hp i).continuousOn).mul continuousOn_const
    refine (continuousOn_finsetSum Finset.univ (fun i _ => h i)).congr ?_
    intro y _
    change back p y.1 y.2 a = _
    simp [back,atForm,jointY]

end Corner.Up
