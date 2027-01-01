module
public import Resonant.Folds.Simple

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


section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {F : A → A} {q : A}

lemma smooth_inverse (hf : ContDiff ℝ ω F) (hz : F q = 0)
    (hi : (fderiv ℝ F q).IsInvertible) :
    ∃ G : A → A, G 0 = q ∧ (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ G y ∧ F (G y) = y) ∧
      ∀ᶠ y in 𝓝 q, G (F y) = y := by
  obtain ⟨T,hT⟩ := hi
  have hd : HasFDerivAt F (T : A →L[ℝ] A) q := by
    rw [hT]
    exact (hf.differentiable (by simp) q).hasFDerivAt
  have hk : (ω : ℕ∞ω) ≠ 0 := by simp
  have h := hf.contDiffAt.hasStrictFDerivAt hd hk
  let G := hf.contDiffAt.localInverse hd hk
  have he : G (F q) = q := h.localInverse_apply_image
  have hg := hf.contDiffAt.to_localInverse hd hk
  have hr : ∀ᶠ y in 𝓝 (F q), F (G y) = y := h.eventually_right_inverse
  rw [hz] at he hg hr
  refine ⟨G,he,?_,h.eventually_left_inverse⟩
  exact ((hg.eventually (by simp)).mono fun _ hy => hy.of_le (by simp : (∞ : ℕ∞ω) ≤ ω)).and hr

lemma fredholm0 {T : A →L[ℝ] A} (ha : 0 < a)
    (hc : IsCompactOperator (fun p => T p - a • p))
    (hi : ∀ w, T w = 0 → w = 0) : T.IsInvertible := by
  obtain ⟨hf,h⟩ := fredholm (A := T) ha hc
  exact injective_inv hf h hi

end

abbrev State (B : Base N) := ℝ × X B
def chart (z u v : X B) (q : State B) : State B :=
  (pair B v (q.2-u),eqn q.1 q.2 z)

lemma chart_smooth (z u v : X B) : ContDiff ℝ ω (chart z u v) := by
  unfold chart
  simp only [eqn,rhs]
  fun_prop

lemma deriv_chart (a : ℝ) (u v z : X B) (b : ℝ) (w : X B) :
    fderiv ℝ (chart z u v) (a,u) (b,w) = (pair B v w,L a u w + b • D u) := by
  have hd : HasDerivAt (fun t : ℝ => chart z u v ((a,u) + t • (b,w)))
      (fderiv ℝ (chart z u v) (a,u) (b,w)) 0 :=
    ((chart_smooth z u v).differentiable (by simp) _).hasFDerivAt.hasLineDerivAt _
  have h := ((pair B v).hasFDerivAt.comp_hasDerivAt _ ((affine u w).sub_const u)).prodMk
    (deriv_eqn (affine a b) (affine u w) (hasDerivAt_const (0:ℝ) z))
  simpa using hd.unique h

lemma reg.chart_inv (hp : reg z (a,u,v)) : (fderiv ℝ (chart z u v) (a,u)).IsInvertible := by
  apply fredholm0 (show 0 < a from hp.1.pos)
  · let e := ContinuousLinearMap.fst ℝ ℝ (X B)
    let i := ContinuousLinearMap.snd ℝ ℝ (X B)
    have h0 := isCompactOperator_of_locallyCompactSpace_dom ((pair B v).comp i - a • e)
    have h1 := (from_S (V a u) i).neg.add (smul_compact e (D u))
    convert prod_compact h0 h1 using 1
    funext q
    rcases q with ⟨b,w⟩
    rw [deriv_chart,L_apply,Prod.smul_mk,Prod.mk_sub_mk]
    exact Prod.ext rfl (show a • w - S B (V a u*w) + b • D u - a • w =
      -S B (V a u*w) + b • D u by abel)
  · rintro ⟨b,w⟩ h
    rw [deriv_chart] at h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    obtain ⟨hb,hw⟩ := hp.tangent h2
    rw [hb,hw,h1,zero_smul]
    rfl

lemma reg.chart_left (hp : reg z (a,u,v)) :
    ∃ G : State B → State B, ∀ᶠ w in 𝓝 (a,u), G (chart z u v w) = w := by
  have h : eqn a u z = 0 := hp.1.eqn
  obtain ⟨G,_,_,hG⟩ := smooth_inverse (chart_smooth z u v)
    (q := (a,u)) (by simp [chart,h]) hp.chart_inv
  exact ⟨G,hG⟩


end Corner.Folds

