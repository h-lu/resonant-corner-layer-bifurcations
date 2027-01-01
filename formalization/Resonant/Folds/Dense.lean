module
public import Resonant.Folds.Parameters

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {R : ℝ} {π : Z →L[ℝ] X B} {O : Set Z} {c : Z}


def joint (R : ℝ) (z : X B) := good R z ∧ apart R z

lemma regular_eq (π : Z →L[ℝ] X B) (O : Set Z) (R : ℝ) :
    RegularParameters O (family π) (fun c => box R (π c)) = {c ∈ O | good R (π c)} := by
  ext c
  simp only [RegularParameters,mem_ofPred_eq,partial_family,good]

lemma regular₂_eq (π : Z →L[ℝ] X B) (O : Set Z) (R : ℝ) :
    RegularParameters O (family₂ π) (fun c => twins R (π c)) = {c ∈ O | apart R (π c)} := by
  ext c
  simp only [RegularParameters,mem_ofPred_eq,partial_both,apart]

lemma open_good (π : Z →L[ℝ] X B) (hR : 0 < R) (ho : IsOpen O) :
    IsOpen {c ∈ O | good R (π c)} := by
  rw [← regular_eq]
  exact Slice.regular_open isOpen_univ ho (family_slices π O) (family_selected π O hR)

lemma open_joint (B : Base N) (hR : 0 < R) : IsOpen {z : X B | joint R z} := by
  let π := ContinuousLinearMap.id ℝ (X B)
  let O := {z ∈ univ | good R (π z)}
  have h := Slice.regular_open isOpen_univ (open_good π hR isOpen_univ)
    (family₂_slices π O) (family₂_selected π O hR)
  rw [regular₂_eq] at h
  simpa only [joint,O,π,ContinuousLinearMap.id_apply,mem_ofPred_eq,mem_univ,true_and] using h

lemma dense_joint (ht : Covers π U) (hR : 0 < R) (ho : IsOpen O)
    (hp : ∀ c ∈ O, Patch (π c) U) :
    O ⊆ closure {c ∈ O | joint R (π c)} := by
  let D := {c ∈ O | good R (π c)}
  have hD : O ⊆ closure D := by
    rw [show D = _ from (regular_eq π O R).symm]
    exact Slice.regular_dense isOpen_univ ho (family_slices π O) (family_selected π O hR)
      (fun c hc p h => family_onto h.1 (hp c hc) ht)
  refine hD.trans (closure_minimal ?_ isClosed_closure)
  have hx := Slice.regular_dense isOpen_univ (open_good π hR ho)
    (family₂_slices π D) (family₂_selected π D hR)
    (fun c hc _ h => family₂_onto hR hc.2 h (hp c hc.1) ht)
  rw [regular₂_eq] at hx
  exact hx.trans (closure_mono (fun _ h => ⟨h.1.1,h.1.2,h.2⟩))

lemma joint.regular (hg : joint R z) (hp : p ∈ box R z) : reg z p :=
  ⟨hp.1,hg.1 _ hp⟩

lemma joint.no_twins (hg : joint R z) : twins R z = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨p,p'⟩ ht
  exact both_not_onto (hg.regular ht.1) (hg.regular ht.2.1) (hg.2 _ ht)


end Corner.Folds

