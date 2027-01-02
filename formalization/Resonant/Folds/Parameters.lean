module
public import Resonant.Folds.Convergence
public import Resonant.Sard.Result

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


section
variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

lemma slices_of_smooth {f : P × Z → Q} (hf : ContDiff ℝ ∞ f) (O : Set Z) :
    Slices univ O f := by
  refine ⟨hf.continuous.continuousOn,?_,fun k L a x _ b _ => ?_⟩
  · have he : PartialX f = fun q => (fderiv ℝ f q).comp (ContinuousLinearMap.inl ℝ P Z) := by
      funext q
      have h : HasFDerivAt (fun p : P => (p,q.2)) (ContinuousLinearMap.inl ℝ P Z) q.1 :=
        (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
      exact ((hf.differentiable (by simp) q).hasFDerivAt.comp q.1 h).fderiv
    rw [he]
    exact ((hf.continuous_fderiv (by simp)).clm_comp continuous_const).continuousOn
  · have h : ContDiff ℝ ∞ (fun y : P × E k => (y.1,a+L y.2)) := by fun_prop
    exact (hf.comp h).contDiffAt

end

def family (π : Z →L[ℝ] X B) (q : Y B × Z) := aug (π q.2) q.1
def family₂ (π : Z →L[ℝ] X B) (q : YY B × Z) := both (π q.2) q.1

lemma family_slices (π : Z →L[ℝ] X B) (O : Set Z) : Slices univ O (family π) := by
  apply slices_of_smooth
  unfold family
  simp only [aug,eqn,rhs,L_apply,V]
  fun_prop

lemma family₂_slices (π : Z →L[ℝ] X B) (O : Set Z) : Slices univ O (family₂ π) := by
  apply slices_of_smooth
  unfold family₂ both
  simp only [aug,eqn,rhs,L_apply,V]
  fun_prop

lemma family_selected (π : Z →L[ℝ] X B) (O : Set Z) (hR : 0 < R) :
    Selected univ O (family π) (fun c => box R (π c)) := by
  refine ⟨fun _ _ _ hp => ⟨mem_univ _,hp.1.2⟩,?_⟩
  exact fun _ _ _ _ ht _ hp => extract_box hR (π.continuous.continuousAt.tendsto.comp ht) hp

lemma family₂_selected (π : Z →L[ℝ] X B) (O : Set Z) (hR : 0 < R) :
    Selected univ O (family₂ π) (fun c => twins R (π c)) := by
  refine ⟨fun _ _ p hp => ⟨mem_univ _,?_⟩,?_⟩
  · rw [family₂,both]
    exact Prod.ext (Prod.ext hp.1.1.2 hp.2.1.1.2) (sub_eq_zero.mpr hp.2.2.1)
  · exact fun _ _ _ _ ht _ hp =>
      extract_twins hR (π.continuous.continuousAt.tendsto.comp ht) hp

def Covers (π : Z →L[ℝ] X B) (U : Set (E N)) := ∀ w, Test B U w → ∃ c, π c = w

lemma partial_family (π : Z →L[ℝ] X B) (p : Y B) (c : Z) :
    PartialX (family π) (p,c) = Jaug (π c) p := by
  simp only [PartialX,family,Jaug]

lemma partial_both (π : Z →L[ℝ] X B) (q : YY B) (c : Z) :
    PartialX (family₂ π) (q,c) = Jboth (π c) q := by
  simp only [PartialX,family₂,Jboth]

lemma family_onto (hp : root (π c) p) (hc : Patch (π c) U) (ht : Covers π U) :
    AugmentedOnto (family π) p c := by
  rw [AugmentedOnto,partial_family]
  have hf := (Jaug_fredholm (π c) hp.pos).1
  refine ⟨hf,onto_of_dual _ hf _ ?_⟩
  intro l hl hd
  apply transverse (a := p.1) (u := p.2.1) (v := p.2.2) hp hc l hl
  intro t h
  obtain ⟨s,rfl⟩ := ht t h
  have he : deriv (fun r : ℝ => family π (p,c+r • s)) 0 = dat (π c) (π s) := by
    simp only [family,map_add,map_smul]
    exact (diff_data ..).deriv
  have hds := hd s
  rw [he] at hds
  exact hds

def good (R : ℝ) (z : X B) := ∀ p ∈ box R z, Function.Surjective (Jaug z p)
def apart (R : ℝ) (z : X B) := ∀ p ∈ twins R z, Function.Surjective (Jboth z p)

lemma family₂_onto (hR : 0 < R) (hg : good R (π c)) {q : YY B} (hp : q ∈ twins R (π c))
    (hc : Patch (π c) U) (ht : Covers π U) : AugmentedOnto (family₂ π) q c := by
  rw [AugmentedOnto,partial_both]
  have hf : (Jboth (π c) q).IsFredholm := both_fredholm hp.1.1 hp.2.1.1
  refine ⟨hf,onto_of_dual _ hf _ ?_⟩
  intro l hl hd
  apply both_transverse ⟨hp.1.1,hg _ hp.1⟩ ⟨hp.2.1.1,hg _ hp.2.1⟩ hc hp.2.2.1
    (twins_ne hR hp) l hl
  intro t h
  obtain ⟨s,rfl⟩ := ht t h
  have he : deriv (fun r : ℝ => family₂ π (q,c+r • s)) 0 =
      ((dat (π c) (π s),dat (π c) (π s)),0) := by
    simp only [family₂,map_add,map_smul]
    exact (diff_both ..).deriv
  have hds := hd s
  rw [he] at hds
  exact hds


end Corner.Folds

