module
public import Resonant.Reduce.Real

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}

variable {A : Resolution B h f} {I : Set ℝ} {ξ η : E k}



lemma cont_P (B : Base N) (h : ℝ) (hf : ClassicalField B.d f) (hg : ClassicalField B.d g) :
    ContinuousOn (P B.d h f g) B.d.closed :=
  ((continuousOn_const.mul (lap_cont hg.1)).add
    ((continuousOn_const.mul ((classical_cont hf).sub (Outside.Barriers.mean_cont B.ok))).mul
      (classical_cont hg))).div_const _

lemma Resolution.action (A : Resolution B h f) (hg : ClassicalField B.d g)
    (hv : Realizes B g v) (he : Acts h A.base v p) : Realizes B (P B.d h f g) p := by
  let q := res B (cont_P B h A.reg hg)
  have hq : Acts h A.base v q := Acts.of_classical A.pos hg A.base_eq hv (fun _ _ => rfl)
  have hh : q = p := sub_eq_zero.mp (A.total fun i => by
    rw [map_sub,A.diagonal hq,A.diagonal he,sub_self])
  rw [← hh]
  exact fun _ => rfl

namespace Part
variable (T : Part A I k)

lemma synth_eq (ξ : E k) : synth T.fields ξ = ∑ i, ξ i • T.fields i := by
  funext x
  simp [synth,Finset.sum_apply]

lemma synth_reg (ξ : E k) : ClassicalField B.d (synth T.fields ξ) := by
  rw [synth_eq]
  exact sum_field (fun i => smul_field (A.mode (T.ix i)).1 _)

lemma synth_real (ξ : E k) : Realizes B (synth T.fields ξ) (T.put ξ) := by
  intro x
  rw [put_apply,ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ContinuousMap.smul_apply,smul_eq_mul,← A.field_eq]; rfl

lemma image_real (ξ : E k) :
    Realizes B (P B.d h f (synth T.fields ξ)) (T.image ξ) :=
  A.action (T.synth_reg ξ) (T.synth_real ξ) (T.acts ξ)

lemma get_real (hg : Realizes B g u) : analyze B.d T.fields g = T.get u := by
  ext i
  rw [get_apply]
  exact (pair_rep (A.field_eq _) hg).symm

lemma cut_real (hg : Realizes B g u) : Realizes B (projection B.d T.fields g) (T.cut u) := by
  rw [projection,T.get_real hg]
  exact T.synth_real _

lemma one_put (ξ : E k) : One (T.put ξ) := One.of_reg (T.synth_reg ξ) (T.synth_real ξ)

lemma one_image (ξ : E k) : One (T.image ξ) :=
  T.image_cut ξ ▸ T.one_put (T.get (T.image ξ))

lemma one_rest (hp : One p) : One (T.rest p) := hp.sub (T.one_put _)

end Part

namespace Part
variable (T : Part A (Icc (-a) a) k) (ha : 0 < a)

lemma represented (hp : One p) (ξ : E k) :
    ∃ ψ : Field N, ClassicalField B.d ψ ∧ Realizes B ψ (T.branch p ξ ha) := by
  have h := T.branch_acts ha p ξ
  have hf := hp.add ((h.one A.pos).clip ha)
  obtain ⟨g,hg,he⟩ := (T.one_image ξ).sub (T.one_rest hf)
  obtain ⟨ψ,hψ,hψ',_⟩ := h.classical A.pos A.reg A.base_eq hg he
  exact ⟨ψ,hψ,hψ'⟩

end Part


end Corner.Reduce

