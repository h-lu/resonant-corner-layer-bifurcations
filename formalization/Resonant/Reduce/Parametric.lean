module
public import Resonant.Reduce.Jets

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}



def parameter (a : ℝ) (z : X B) (q : State B) : State B := (q.1-a,eqn q.1 q.2 z)

lemma parameter_smooth (a : ℝ) (z : X B) : ContDiff ℝ ω (parameter a z) := by
  unfold parameter
  simp only [eqn,rhs]
  fun_prop

lemma parameter_deriv (a b : ℝ) (u z v : X B) :
    fderiv ℝ (parameter a z) (a,u) (b,v) = (b,L a u v + b • D u) := by
  have hd : HasDerivAt (fun t : ℝ => parameter a z ((a,u) + t • (b,v)))
      (fderiv ℝ (parameter a z) (a,u) (b,v)) 0 :=
    ((parameter_smooth a z).differentiable (by simp) _).hasFDerivAt.hasLineDerivAt _
  have h := ((affine a b).sub_const a).prodMk
    (deriv_eqn (affine a b) (affine u v) (hasDerivAt_const (0:ℝ) z))
  simpa using hd.unique h

lemma parameter_inv (ha : 0 < a) (hi : ∀ v, L a u v = 0 → v = 0) (z : X B) :
    (fderiv ℝ (parameter a z) (a,u)).IsInvertible := by
  apply fredholm0 ha
  · let e := ContinuousLinearMap.fst ℝ ℝ (X B)
    let i := ContinuousLinearMap.snd ℝ ℝ (X B)
    have h0 := isCompactOperator_of_locallyCompactSpace_dom (e - a • e)
    have h1 := (from_S (V a u) i).neg.add (smul_compact e (D u))
    convert prod_compact h0 h1 using 1
    funext q
    rcases q with ⟨b,w⟩
    rw [parameter_deriv,L_apply,Prod.smul_mk,Prod.mk_sub_mk]
    exact Prod.ext rfl (show a • w - S B (V a u*w) + b • D u - a • w =
      -S B (V a u*w) + b • D u by abel)
  · rintro ⟨b,w⟩ hh
    rw [parameter_deriv] at hh
    obtain ⟨h1,h2⟩ := Prod.mk.inj hh
    rw [h1,zero_smul,add_zero] at h2
    exact Prod.ext h1 (hi _ h2)

lemma solve_parameter (hh : 0 < h) (he : eqn (h^3) u z = 0)
    (hi : ∀ v, L (h^3) u v = 0 → v = 0) :
    ∃ b > 0, ∃ W : ℝ → X B, W h = u ∧
      ∀ᶠ t in 𝓝 h, 0 < t ∧ ContDiffAt ℝ ∞ W t ∧ eqn (t^3) (W t) z = 0 ∧
        ∀ v, dist v u < b → eqn (t^3) v z = 0 → v = W t := by
  obtain ⟨G,hG,hr,hl⟩ := smooth_inverse (parameter_smooth (h^3) z)
    (q := (h^3,u)) (by simp [parameter,he]) (parameter_inv (pow_pos hh _) hi z)
  let p := fun t : ℝ => (t^3-h^3,(0 : X B))
  have hp : ContDiff ℝ ∞ p := by unfold p; fun_prop
  have h0 : p h = 0 := by simp [p]
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp hl
  refine ⟨b,hb,fun t => (G (p t)).2,by simp only [h0,hG],?_⟩
  rw [← h0] at hr
  have ht : ContinuousAt (fun t : ℝ => t^3) h := by fun_prop
  filter_upwards [Ioi_mem_nhds hh,hp.continuous.continuousAt.eventually hr,
    ht.eventually (ball_mem_nhds _ hb)] with t hpos H Ht
  obtain ⟨hg,hg'⟩ := H
  have heq : G (p t) = (t^3,(G (p t)).2) :=
    Prod.ext (sub_left_inj.mp (congrArg Prod.fst hg')) rfl
  refine ⟨hpos,(hg.comp t hp.contDiffAt).snd,?_,fun v hv he' => ?_⟩
  · rw [heq] at hg'
    exact congrArg Prod.snd hg'
  · have H : (t^3,v) ∈ ball (h^3,u) b := by
      rw [mem_ball,Prod.dist_eq]
      exact max_lt Ht hv
    have hh' : G (parameter (h^3) z (t^3,v)) = (t^3,v) := hb' H
    have hp' : parameter (h^3) z (t^3,v) = p t := Prod.ext rfl he'
    rw [hp'] at hh'
    exact (congrArg Prod.snd hh').symm


end Corner.Reduce

