module
public import Resonant.AxisPlanes.Affine

@[expose] public noncomputable section
namespace Corner.AxisPlanes
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open PairAxes CircleFrame PhaseFiber
variable {D E₀ : PairAxes.Two} {U₀ : Axes k m n}
    {θ φ : E 1} {v w₀ : E 3} {ξ η : E 4} {u₁ u₂ : E 2} {R : ℝ}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma derivative_join {f : Z → E m} {g : Z → E n} {x : Z}
    (U : Axes k m n) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (y : Z) :
    fderiv ℝ (fun z => U.join (f z) (g z)) x y =
      U.join (fderiv ℝ f x y) (fderiv ℝ g x y) := by
  have he := U.split.symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  exact DFunLike.congr_fun he.fderiv y

lemma inject (ht : Fundamental θ) (hp : Fundamental φ) (hv : ‖v‖ < R) (hw : ‖w₀‖ < R)
    (he : (family D R).point θ v = (family D R).point φ w₀) :
    θ = φ ∧ v = w₀ := by
  rw [point,point] at he
  obtain ⟨h₁,h₂⟩ := ip _ _ _ _ _ he
  obtain ⟨he,hv⟩ := CircleNormal.unique ht hp ((plane3.bound₁ _).trans_lt hv)
    ((plane3.bound₁ _).trans_lt hw) h₁
  exact ⟨he,plane3.ext hv h₂⟩

def fst : E 1 × E 3 →L[ℝ] E 1 × E 1 :=
  (ContinuousLinearMap.fst ℝ _ _).prod (plane3.fst.comp (ContinuousLinearMap.snd ℝ _ _))

def snd : E 1 × E 3 →L[ℝ] E 2 := plane3.snd.comp (ContinuousLinearMap.snd ℝ _ _)

set_option synthInstance.maxHeartbeats 65000 in
lemma jacobian (D : PairAxes.Two) (θ : E 1) (hv : ‖v‖ < R) :
    Function.Bijective (fderiv ℝ (Function.uncurry (family D R).point) (θ,v)) := by
  let f := Function.uncurry (CircleNormal.circle R).point
  have hd : Differentiable ℝ f := (CircleNormal.circle R).smooth.differentiable (by simp)
  have hf := (hd (fst (θ,v))).hasFDerivAt.comp (θ,v) fst.hasFDerivAt
  have he : Function.uncurry (family D R).point =
      fun p => D.join ((f ∘ fst) p) (snd p) := funext fun p => point D R p.1 p.2
  rw [he]
  apply bij (by simp [E,Module.finrank_prod])
  rintro ⟨x,y⟩ h
  rw [derivative_join _ hf.differentiableAt (snd.differentiable _),hf.fderiv,
    snd.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply] at h
  have h₁ := congrArg D.fst h
  have h₂ := congrArg D.snd h
  rw [D.left,map_zero] at h₁
  rw [D.right,map_zero] at h₂
  have hi := (CircleNormal.bij θ ((plane3.bound₁ _).trans_lt hv)).1
  have hh : (x,plane3.fst y) = 0 := hi (h₁.trans (map_zero _).symm)
  rw [Prod.mk_eq_zero] at hh ⊢
  exact ⟨hh.1,plane3.ext (hh.2.trans (map_zero _).symm) (h₂.trans (map_zero _).symm)⟩

end Corner.AxisPlanes
