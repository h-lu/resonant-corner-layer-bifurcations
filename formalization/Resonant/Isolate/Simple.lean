module
public import Resonant.Crossing.Fixed

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing
variable {B : Base N} {f g φ ψ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}

/-- Simplicity in the fixed Neumann resolvent picture. -/
structure Simple (p : X B) (a : ℝ) (v : X B) : Prop where
  fixed : Fixed p a v
  unit : pair B v v = 1
  trivial : ∀ w, Fixed p a w → pair B v w = 0 → w = 0

lemma Simple.project (hs : Simple p a v) (hw : Fixed p a w) :
    w = pair B v w • v := by
  apply sub_eq_zero.mp
  apply hs.trivial
  · rw [Fixed,mul_sub,smul_sub,sub_add_sub_comm,map_sub,hw,(hs.fixed.smul _)]
  rw [map_sub,map_smul,smul_eq_mul,hs.unit,mul_one,sub_self]

lemma Simple.sign (hs : Simple p a v) (hw : Fixed p a w) (hn : pair B w w = 1) :
    w = v ∨ w = -v := by
  have he := hs.project hw
  conv_lhs at hn => rw [he]
  rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,hs.unit,mul_one,← sq] at hn
  rcases sq_eq_one_iff.mp hn with h|h
  · left; rwa [h,one_smul] at he
  · right; rwa [h,neg_smul,one_smul] at he

lemma Simple.replace (hs : Simple p a v) (hw : Fixed p a w) (hn : pair B w w = 1) :
    Simple p a w := by
  refine ⟨hw,hn,fun u hu hz => hs.trivial u hu ?_⟩
  rcases hs.sign hw hn with rfl|he
  · exact hz
  rwa [he,map_neg,neg_apply,neg_eq_zero] at hz

lemma one_index (A : Resolution B h f) (hc : Count B.d h f {a} 1) :
    ∃ i, ∀ j, A.val j = a ↔ j = i := by
  obtain ⟨i,hi⟩ := Set.ncard_eq_one.mp ((A.count bddAbove_singleton).unique hc)
  exact ⟨i,fun j => show j ∈ A.val ⁻¹' {a} ↔ j ∈ ({i} : Set ℕ) by rw [hi]⟩

lemma simple_of_count (A : Resolution B h f) (hc : Count B.d h f {a} 1)
    (he : Acts h A.base v (a • v)) (hn : pair B v v = 1) :
    Simple (pot (h^3) A.base) (a/h^2) v := by
  obtain ⟨i,hi⟩ := one_index A hc
  refine Simple.replace (v := A.vec i) ?_ ((fixed_acts A.pos ..).mpr he) hn
  refine ⟨(fixed_acts A.pos ..).mpr ?_,by simp [A.ortho],fun w hw hw' => ?_⟩
  · rw [← (hi i).mpr rfl]
    exact A.acts i
  rw [fixed_acts A.pos] at hw
  apply A.total
  intro j
  have hd := A.diagonal hw j
  rw [map_smul,smul_eq_mul] at hd
  rcases mul_eq_mul_right_iff.mp hd with hh|hh
  · obtain rfl := (hi j).mp hh.symm
    exact hw'
  exact hh

lemma simple_of_mode (ht : At B U h) (hc : Count B.d h (U h) {a} 1)
    (hφ : Mode B.d h (U h) a φ) (hv : ∀ x : B.d.closed, φ x = v x) :
    Simple (potential B U h) (a/h^2) v := by
  rw [ht.potential]
  exact simple_of_count ht.spectrum hc
    (Acts.of_classical ht.pos hφ.1 ht.spectrum.base_eq hv fun x hx => by rw [hφ.2.2 _ hx,hv]; rfl)
    ((pair_rep hv hv).trans hφ.2.1)

end Corner.Isolate
