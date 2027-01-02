module
public import Resonant.Folds.Chart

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


abbrev Quad (B : Base N) := Y B × ℝ

def border (z u v : X B) (x : Quad B) : Quad B :=
  (aug z x.1 - x.2 • (0,0,S B x.1.2.2),pair B v (x.1.2.1-u))

lemma border_smooth (z u v : X B) : ContDiff ℝ ω (border z u v) := by
  unfold border
  simp only [aug,eqn,rhs,L_apply,V]
  fun_prop

lemma deriv_border (z u v : X B) (p q : Y B) (c : ℝ) :
    fderiv ℝ (border z u v) (p,0) (q,c) =
      (Jaug z p q - c • (0,0,S B p.2.2),pair B v q.2.1) := by
  have hd : HasDerivAt (fun t : ℝ => border z u v ((p,(0:ℝ)) + t • (q,c)))
      (fderiv ℝ (border z u v) (p,0) (q,c)) 0 :=
    ((border_smooth z u v).differentiable (by simp) _).hasFDerivAt.hasLineDerivAt _
  have ha : HasDerivAt (fun t : ℝ => aug z (p+t • q)) (Jaug z p q) 0 :=
    ((smooth_aug z).differentiable (by simp) _).hasFDerivAt.hasLineDerivAt _
  have hb := (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk
    ((hasDerivAt_const (0:ℝ) (0:X B)).prodMk
      ((S B).hasFDerivAt.comp_hasDerivAt _ (affine p.2.2 q.2.2)))
  have hh := (ha.sub ((affine (0:ℝ) c).smul hb)).prodMk
    ((pair B v).hasFDerivAt.comp_hasDerivAt _ ((affine p.2.1 q.2.1).sub_const u))
  simpa using hd.unique hh

lemma border_small (z u v : X B) (p : Y B) : IsCompactOperator
    (fun q => fderiv ℝ (border z u v) (p,0) q - p.1 • q) := by
  let e := ContinuousLinearMap.fst ℝ (Y B) ℝ
  let i := ContinuousLinearMap.snd ℝ (Y B) ℝ
  let j : Quad B →L[ℝ] X B := (ContinuousLinearMap.fst ℝ (X B) (X B)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (X B × X B)).comp e)
  have h1 := ((Jaug_compact z p).comp_clm e).sub (smul_compact i (0,0,S B p.2.2))
  have h2 := isCompactOperator_of_locallyCompactSpace_dom ((pair B v).comp j - p.1 • i)
  convert prod_compact h1 h2 using 1
  funext x
  rcases x with ⟨q,c⟩
  rw [deriv_border,Prod.smul_mk,Prod.mk_sub_mk]
  exact Prod.ext (sub_right_comm _ _ _) rfl

lemma reg.border_inv (hp : reg z (a,u,v)) :
    (fderiv ℝ (border z u v) ((a,u,v),0)).IsInvertible := by
  apply fredholm0 (show 0 < a from hp.1.pos) (border_small z u v (a,u,v))
  rintro ⟨⟨b,w,r⟩,c⟩ h
  rw [deriv_border] at h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  have h3 := sub_eq_zero.mp h1
  have h4 := h3
  rw [Jaug_apply,Prod.smul_mk,Prod.smul_mk,smul_zero,smul_zero] at h4
  obtain ⟨he,hk⟩ := Prod.mk.inj (Prod.mk.inj h4).2
  obtain ⟨hb,hw⟩ := hp.tangent he
  rw [h2,zero_smul] at hw
  rw [hb,hw,mul_zero,map_zero,smul_zero,add_zero,zero_smul,add_zero] at hk
  have hc := congrArg (covector a u v) hk
  rw [covector_L hp.1.ker,map_smul,smul_eq_mul,covector_norm hp.1] at hc
  have hc' := (mul_eq_zero.mp hc.symm).resolve_right (show 0 < a from hp.1.pos).ne'
  rw [hc',zero_smul,← map_zero (Jaug z (a,u,v))] at h3
  exact Prod.ext (hp.inv.injective h3) hc'

lemma border_eq (z u v : X B) (x : Quad B) (t : ℝ) :
    border z u v x = (0,t) ↔
      pair B x.1.2.2 x.1.2.2 = 1 ∧ eqn x.1.1 x.1.2.1 z = 0 ∧
      L x.1.1 x.1.2.1 x.1.2.2 = x.2 • S B x.1.2.2 ∧ pair B v (x.1.2.1-u) = t := by
  simp [border,Prod.ext_iff,aug,sub_eq_zero,and_assoc]


end Corner.Folds

