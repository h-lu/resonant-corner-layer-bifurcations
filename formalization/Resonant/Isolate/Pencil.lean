module
public import Resonant.Isolate.Simple
public import Resonant.Folds.Chart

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

abbrev Triple (B : Base N) := X B × ℝ × X B

def source (x : Triple B) : X B := (1-x.1)*x.2.2 + x.2.1 • x.2.2

def equation (p : X B) (x : Triple B) : Triple B :=
  (x.1-p,pair B x.2.2 x.2.2-1,x.2.2 - S B (source x))

lemma smooth_equation (p : X B) : ContDiff ℝ ω (equation p) := by
  unfold equation source
  fun_prop

lemma equation_deriv (p v q w : X B) (a b : ℝ) :
    fderiv ℝ (equation p) (p,a,v) (q,b,w) =
      (q,2*pair B v w,w - S B ((-q*v + (1-p)*w) + (b • v + a • w))) := by
  have hd : HasDerivAt (fun t : ℝ => equation p ((p,a,v) + t • (q,b,w)))
      (fderiv ℝ (equation p) (p,a,v) (q,b,w)) 0 :=
    ((smooth_equation p).differentiable (by simp) _).hasFDerivAt.hasLineDerivAt _
  have hs := (((affine p q).const_sub 1).mul (affine v w)).add
    ((affine a b).smul (affine v w))
  have he := ((affine p q).sub_const p).prodMk ((deriv_pair (affine v w)).prodMk
    ((affine v w).sub ((S B).hasFDerivAt.comp_hasDerivAt _ hs)))
  simpa [add_comm (a • S B w) (b • S B v)] using hd.unique he

lemma compact_equation (p v : X B) (a : ℝ) :
    IsCompactOperator (fun x => fderiv ℝ (equation p) (p,a,v) x - (1:ℝ) • x) := by
  let e := ContinuousLinearMap.fst ℝ (X B) (ℝ × X B)
  let j := ContinuousLinearMap.snd ℝ (X B) (ℝ × X B)
  let i := (ContinuousLinearMap.fst ℝ ℝ (X B)).comp j
  let z := (ContinuousLinearMap.snd ℝ ℝ (X B)).comp j
  let g := (-(ContinuousLinearMap.mul ℝ (X B) v).comp e +
    (ContinuousLinearMap.mul ℝ (X B) (1-p)).comp z) + (i.smulRight v + a • z)
  have hf := isCompactOperator_of_locallyCompactSpace_dom ((2:ℝ) • (pair B v).comp z - i)
  have hg := ((S_compact B).comp_clm g).neg
  have h0 : IsCompactOperator (fun _ : Triple B => (0:X B)) := isCompactOperator_zero
  convert prod_compact h0 (prod_compact hf hg) using 1
  funext x
  obtain ⟨q,b,w⟩ := x
  rw [equation_deriv,one_smul,Prod.mk_sub_mk,Prod.mk_sub_mk,sub_self,sub_right_comm,
    sub_self,zero_sub,neg_mul,mul_comm q v]
  rfl

lemma Simple.equation_inv (hs : Simple p a v) :
    (fderiv ℝ (equation p) (p,a,v)).IsInvertible := by
  apply fredholm0 one_pos (compact_equation p v a)
  rintro ⟨q,b,w⟩ he
  rw [equation_deriv] at he
  obtain ⟨hq,he⟩ := Prod.mk.inj he
  obtain ⟨hw,h⟩ := Prod.mk.inj he
  rw [hq,neg_zero,zero_mul,zero_add,sub_eq_zero] at h
  have hu := S_symmetric ((1-p)*v + a • v) ((1-p)*w + (b • v + a • w))
  rw [hs.fixed,← h,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    map_add,add_apply,map_smul,smul_apply,smul_eq_mul,pair_mul,hs.unit] at hu
  have hb : b = 0 := by linarith only [hu]
  rw [hb,zero_smul,zero_add] at h
  exact Prod.ext hq (Prod.ext hb (hs.trivial w h.symm (by linarith only [hw])))


lemma Simple.local_pair (hs : Simple p a v) :
    ∃ (l : X B → ℝ) (e : X B → X B), l p = a ∧ e p = v ∧
      ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ l q ∧ ContDiffAt ℝ ∞ e q ∧
        pair B (e q) (e q) = 1 ∧ Fixed q (l q) (e q) := by
  have hz : equation p (p,a,v) = 0 := by
    have h := hs.fixed
    unfold Fixed at h
    simp only [equation,source,h,hs.unit,sub_self]; rfl
  obtain ⟨G,hG,hr,_⟩ := smooth_inverse (smooth_equation p) hz hs.equation_inv
  let f : X B → Triple B := fun q => (q-p,0,0)
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have he : f p = 0 := by simp only [f,sub_self]; rfl
  refine ⟨fun q => (G (f q)).2.1,fun q => (G (f q)).2.2,by simp only [he,hG],by simp only [he,hG],?_⟩
  rw [← he] at hr
  filter_upwards [hf.continuous.continuousAt.eventually hr] with q hq
  obtain ⟨hg,heq⟩ := hq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj heq
  obtain ⟨hn,hs'⟩ := Prod.mk.inj h₂
  refine ⟨(hg.comp _ hf.contDiffAt).snd.fst,(hg.comp _ hf.contDiffAt).snd.snd,
    sub_eq_zero.mp hn,?_⟩
  have hq' := (sub_left_inj.mp h₁)
  unfold source at hs'
  rwa [hq',sub_eq_zero,eq_comm] at hs'

end Corner.Isolate
