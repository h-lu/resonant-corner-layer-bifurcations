module
public import Resonant.Reduce.Fixed

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}

variable {A : Resolution B h f} {I : Set ℝ} {ξ η : E k}



def Realizes (B : Base N) (f : Field N) (u : X B) := ∀ x : B.d.closed, f x = u x

lemma Realizes.eq (h : Realizes B f u) (k : Realizes B g u) : Same B.d f g :=
  fun x hx => (h ⟨x,hx⟩).trans (k ⟨x,hx⟩).symm

lemma Realizes.add (h : Realizes B f u) (k : Realizes B g v) :
    Realizes B (f+g) (u+v) := by intro x; rw [Pi.add_apply,ContinuousMap.add_apply,h x,k x]

lemma Realizes.sub (h : Realizes B f u) (k : Realizes B g v) :
    Realizes B (f-g) (u-v) := by intro x; rw [Pi.sub_apply,ContinuousMap.sub_apply,h x,k x]

lemma Realizes.smul (h : Realizes B f u) (c : ℝ) :
    Realizes B (c • f) (c • u) := by intro x; rw [Pi.smul_apply,ContinuousMap.smul_apply,h x]

lemma Realizes.norm_lt (h : Realizes B f u) (ha : ∀ x ∈ B.d.closed, |f x| < a) : ‖u‖ < a := by
  obtain ⟨x,hx⟩ := B.ok.2.2.2.2.1
  obtain ⟨y,_,hm⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set ↥B.d.closed).Nonempty from ⟨⟨x,hx.1⟩,trivial⟩) u.continuous.norm.continuousOn
  have ht := ha y y.2
  rw [h y,← Real.norm_eq_abs] at ht
  exact lt_of_le_of_lt ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => hm trivial) ht

lemma Realizes.strict (h : Realizes B f u) (ha : ‖u‖ < a) :
    ∀ x ∈ B.d.closed, |f x| < a := by
  intro x hx
  rw [h ⟨x,hx⟩,← Real.norm_eq_abs]
  exact (u.norm_coe_le_norm _).trans_lt ha

lemma plus_field {d : Data N} (hf : ClassicalField d f) (hg : ClassicalField d g) :
    ClassicalField d (f+g) := by
  refine ⟨fun x hx => (hf.1 _ hx).add (hg.1 _ hx),?_⟩
  intro x hx v hv
  have hh := frontier_subset_closure hx
  rw [fderiv_add ((hf.1 _ hh).differentiableAt (by decide)) ((hg.1 _ hh).differentiableAt (by decide)),
    add_apply,hf.2 _ hx _ hv,hg.2 _ hx _ hv,add_zero]

lemma smul_field {d : Data N} (hf : ClassicalField d f) (c : ℝ) : ClassicalField d (c • f) := by
  refine ⟨fun x hx => contDiffAt_const.smul (hf.1 _ hx),?_⟩
  intro x hx v hv
  rw [fderiv_const_smul_field,Pi.smul_apply,smul_apply,hf.2 _ hx _ hv,smul_zero]

lemma sum_field {d : Data N} {ι : Type} {p : ι → Field N} {s : Finset ι}
    (hp : ∀ i, ClassicalField d (p i)) : ClassicalField d (∑ i ∈ s,p i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact const_classical d 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact plus_field (hp i) ih

def One (u : X B) := ∃ f, (∀ x ∈ B.d.closed, ContDiffAt ℝ 1 f x) ∧ Realizes B f u

lemma One.of_reg (hf : ClassicalField B.d f) (hu : Realizes B f u) : One u :=
  ⟨f,fun _ hx => (hf.1 _ hx).of_le (by decide),hu⟩

lemma One.add (hu : One u) (hv : One v) : One (u+v) := by
  obtain ⟨_,hf,he⟩ := hu
  obtain ⟨_,hg,hk⟩ := hv
  exact ⟨_,fun _ hx => (hf _ hx).add (hg _ hx),he.add hk⟩

lemma One.sub (hu : One u) (hv : One v) : One (u-v) := by
  obtain ⟨_,hf,he⟩ := hu
  obtain ⟨_,hg,hk⟩ := hv
  exact ⟨_,fun _ hx => (hf _ hx).sub (hg _ hx),he.sub hk⟩

lemma One.clip (hu : One u) (ha : 0 < a) : One (nonlinear ha u) := by
  obtain ⟨f,hf,he⟩ := hu
  refine ⟨clippedSquare (a/4) ∘ f,fun x hx => (clip_c1 (by positivity)).contDiffAt.comp x
    (hf _ hx),fun x => ?_⟩
  rw [Function.comp_apply,he x,nonlinear_apply]

lemma Acts.one (hv : Acts h u v p) (hh : 0 < h) : One v := by
  obtain ⟨f,hf,hv⟩ := hv.first hh
  exact ⟨f,fun _ _ => hf.contDiffAt,hv⟩


end Corner.Reduce

