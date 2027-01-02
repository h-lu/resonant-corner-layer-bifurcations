module
public import Resonant.Shell.Geometry
public import Resonant.Tube.Integral

@[expose] public noncomputable section
namespace Corner.ShellPolar
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}
open Physical Outside
variable {i j : Fin N} {F : E N →ₗ[ℝ] E N}

lemma gradient (hx : x ≠ 0) : _root_.gradient (shell N).q x = direction x :=
  gradient_radial hx 1

lemma unit_normal (hx : x ≠ 0) : (shell N).normal x = direction x := by
  rw [Data.normal,Data.κ,gradient hx,unit_iff.mp (direction_mem hx),inv_one,one_smul]

lemma derivative_norm (hx : x ≠ 0) (v : E N) :
    fderiv ℝ (fun y : E N => ‖y‖) x v = inner ℝ (direction x) v := by
  have he := DFunLike.congr_fun (toDual_gradient (𝕜 := ℝ) (f := (shell N).q) (x := x)) v
  rw [gradient hx] at he
  change inner ℝ (direction x) v = fderiv ℝ (fun y : E N => ‖y‖ - 1) x v at he
  rwa [fderiv_sub_const,eq_comm] at he

lemma derivative_normal (hx : x ∈ sphere N) (v : E N) :
    fderiv ℝ (shell N).normal x v = v - (inner ℝ x v) • x := by
  have hn := unit_ne hx
  have he : (shell N).normal =ᶠ[𝓝 x] direction :=
    (eventually_ne_nhds hn).mono fun _ h => unit_normal h
  have hf : DifferentiableAt ℝ (fun x : E N => ‖x‖) x := differentiableAt_fun_id.norm ℝ hn
  have hd := ((hasDerivAt_inv (norm_ne_zero_iff.mpr hn)).comp_hasFDerivAt x hf.hasFDerivAt).smul (hasFDerivAt_id x)
  rw [he.fderiv_eq]
  have hdir : direction x = x := by rw [direction,unit_iff.mp hx,inv_one,one_smul]
  have ht := DFunLike.congr_fun hd.fderiv v
  change fderiv ℝ direction x v = _ at ht
  rw [ht]
  simp [derivative_norm hn,hdir,unit_iff.mp hx,sub_eq_add_neg]

lemma pivot (y : E N) (hy : y ∈ sphere N) (i : Fin N) :
    ∃ b : OrthonormalBasis (Fin N) ℝ (E N), b i = y := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let g := (Submodule.span ℝ ({b i - y} : Set (E N)))ᗮ.reflection
  refine ⟨b.map g,?_⟩
  rw [OrthonormalBasis.map_apply]
  exact Submodule.reflection_sub ((b.orthonormal.1 i).trans (unit_iff.mp hy).symm)

end Corner.ShellPolar
