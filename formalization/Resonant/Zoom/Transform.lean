module
public import Resonant.Smooth.Product
public import Resonant.Outside.Rounding

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


lemma lap_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Lap (fun y => f y - g y) x = Lap f x - Lap g x := hf.laplacian_sub hg

lemma lap_mul (c : ℝ) (hf : ContDiffAt ℝ 2 f x) :
    Lap (fun y => c * f y) x = c * Lap f x :=
  InnerProductSpace.laplacian_smul c hf

lemma lap_affine (L : E N ≃ₗᵢ[ℝ] E N) (hf : ContDiffAt ℝ 2 f x) :
    Lap (fun z => f (x+L z)) 0 = Lap f x := by
  have ha : ContDiffAt ℝ 2 f (x+L 0) := by simpa using hf
  let p := fun t => x + L t
  have hp : ContDiff ℝ 2 p := contDiff_const.add L.contDiff
  have hd : fderiv ℝ p = fun _ => L.toContinuousLinearEquiv.toContinuousLinearMap :=
    funext fun _ => (L.hasFDerivAt.const_add x).fderiv
  rw [lap_hess, Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    ((EuclideanSpace.basisFun (Fin N) ℝ).map L)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Hess (f ∘ p) 0 _ _ = _
  rw [Hess_chain hp.contDiffAt ha,hd,iteratedFDeriv_two_apply]
  simp [p,Hess,standard]

lemma lap_translate (f : Field N) (x v : E N) :
    Lap (fun z => f (x+z)) v = Lap f (x+v) := by
  simp only [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin N) ℝ),iteratedFDeriv_comp_add_left]

lemma lap_linear (l : E N →L[ℝ] ℝ) (r : ℝ) :
    Lap (fun z => r+l z) x = 0 := by
  have hd : fderiv ℝ (fun z => r + l z) = fun _ => l :=
    funext fun _ => (l.hasFDerivAt.const_add r).fderiv
  simp [lap_hess,Hess,hd]

lemma lap_parabola (e : E N) (he : ‖e‖ = 1) (r : ℝ) :
    Lap (fun z => 4 * (r+2*height e z) - (r+2*height e z)^2) x = -8 := by
  let l : E N →L[ℝ] ℝ := (2:ℝ) • height e
  let p : Field N := fun z => r+l z
  have hp : ContDiffAt ℝ 2 p x := contDiffAt_const.add l.contDiff.contDiffAt
  have hd : gradient p x = (2:ℝ) • e := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left,(l.hasFDerivAt.const_add r).fderiv,real_inner_smul_left]
    rfl
  have hz : Lap p x = 0 := lap_linear l r
  change Lap (fun z => 4*p z - (p z)^2) x = _
  rw [lap_sub (contDiffAt_const.mul hp) (hp.pow 2),lap_mul _ hp,
    show (fun z => (p z)^2) = p*p by ext z; simp [sq],Outside.lap_square hp,hz,hd,
    norm_smul,he]
  norm_num

end Corner.Zoom

