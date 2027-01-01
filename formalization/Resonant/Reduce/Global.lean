module
public import Resonant.Reduce.Physical

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}

variable {A : Resolution B h (U h)} {ξ η : E k}
namespace Part
variable (T : Part A (Icc (-a) a) k) (ha : 0 < a)



def reduced (p : X B) (ξ : E k) :=
  T.get (T.image ξ + (p + nonlinear ha (T.branch p ξ ha)))

lemma modified_real (hp : Realizes B (residual B.d U h) p) (hg : Realizes B g v) :
    Realizes B (modified B.d h (a/4) U g) (p + nonlinear ha v) := by
  refine hp.add (g := clippedSquare (a/4) ∘ g) ?_
  intro x
  rw [Function.comp_apply,hg x,nonlinear_apply]

lemma branch_complement (hp : Realizes B (residual B.d U h) p)
    (hg : ClassicalField B.d g) (hw : Realizes B g (T.branch p ξ ha)) :
    Complement B.d h (a/4) U T.fields ξ g := by
  refine ⟨hg,(T.get_real hw).trans (T.branch_get ha p ξ),fun x hx => ?_⟩
  have he := (T.branch_acts ha p ξ).sub (T.acts ξ)
  rw [sub_right_comm,sub_self,zero_sub,rest_apply,neg_sub] at he
  have hh := A.action (sub_classical hg (T.synth_reg ξ)) (hw.sub (T.synth_real ξ)) he
  have hm := modified_real ha hp hw
  exact hh.eq ((T.cut_real hm).sub hm) (subset_closure hx)

lemma complement_back (hp : Realizes B (residual B.d U h) p)
    (hc : Complement B.d h (a/4) U T.fields ξ g) (hw : Realizes B g v) :
    v = T.branch p ξ ha := by
  have hm := modified_real ha hp hw
  have H := Acts.of_classical A.pos (sub_classical hc.1 (T.synth_reg ξ)) A.base_eq
    (hw.sub (T.synth_real ξ)) (p := T.cut (p + nonlinear ha v) - (p + nonlinear ha v))
    (fun x hx => (hc.2.2 x hx).trans (((T.cut_real hm).sub hm) x))
  have hv := (Acts.zero h A.base).sub H
  rw [zero_sub,neg_sub,zero_sub,neg_sub] at hv
  have hz : T.get (T.put ξ - v) = 0 := by
    rw [map_sub,T.get_put,← T.get_real hw,hc.2.1,sub_self]
  have ht := T.unique ha hz (p := p+nonlinear ha v) hv
  refine (T.fixed ha p ξ).choose_spec.2 v ?_
  change T.put ξ - T.inv ha (p+nonlinear ha v) = v
  rw [← ht,sub_sub_cancel]

lemma global (hp : Realizes B (residual B.d U h) p) {w : E k → Field N}
    (hs : ∀ ξ, ClassicalField B.d (w ξ)) (hw : ∀ ξ, Realizes B (w ξ) (T.branch p ξ ha)) :
    GlobalGraph B.d h (a/4) U T.fields w (T.reduced ha p) := by
  intro ξ
  refine ⟨T.branch_complement ha hp (hs ξ) (hw ξ),fun y hy => ?_,?_⟩
  · let v := res B (classical_cont hy.1)
    have hv : Realizes B y v := fun _ => rfl
    have he := T.complement_back ha hp hy hv
    rw [he] at hv
    exact hv.eq (hw ξ)
  · exact (T.get_real ((T.image_real ξ).add (modified_real ha hp (hw ξ)))).symm

end Part


end Corner.Reduce

