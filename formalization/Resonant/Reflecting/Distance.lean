module
public import Resonant.Reflecting.Interior

@[expose] public noncomputable section
namespace Corner.Reflecting
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}

def radius (y : E N) : Field N := fun x => dist x y

lemma radius_diff (hne : x ≠ y) : DifferentiableAt ℝ (radius y) x := by
  unfold radius
  simp only [dist_eq_norm]
  exact (differentiableAt_id.sub_const y).norm ℝ (sub_ne_zero.mpr hne)

lemma radius_eq (hne : x ≠ y) (n : E N) :
    dist x y * fderiv ℝ (radius y) x n = -⟪n,y-x⟫ := by
  have hh := ((radius_diff hne).hasFDerivAt.pow 2).fderiv
  have he := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq).fderiv
  rw [show (fun z => (radius y z)^2) = (fun z => ‖id z - y‖^2) by
    ext z; simp [radius,dist_eq_norm],he] at hh
  have h := DFunLike.congr_fun hh n
  simp [two_smul] at h
  rw [real_inner_comm,inner_sub_left]
  change radius y x * _ = _
  linarith

def test (f g p : Field N) (ρ : ℝ) (y : E N) : Field N :=
  fun z => (f z + g y) - arc ρ (radius y z)*(p z + p y)

lemma test_eq (f g p : Field N) (ρ : ℝ) (x y : E N) :
    test f g p ρ y x = score f g p ρ (x,y) := by
  simp only [test,score,radius]
  ring

lemma normal_test (hne : x ≠ y) (hf : DifferentiableAt ℝ f x) (hp : DifferentiableAt ℝ p x)
    (g : Field N) (ρ : ℝ) (n : E N) :
    DifferentiableAt ℝ (test f g p ρ y) x ∧
    fderiv ℝ (test f g p ρ y) x n = fderiv ℝ f x n -
      ((4*ρ-2*dist x y)*fderiv ℝ (radius y) x n * (p x + p y) +
        arc ρ (dist x y)*fderiv ℝ p x n) := by
  have h := (radius_diff hne).hasFDerivAt
  have he := (hf.hasFDerivAt.add_const (g y)).sub
    (((h.const_mul (4*ρ)).sub (h.pow 2)).mul (hp.hasFDerivAt.add_const (p y)))
  refine ⟨he.differentiableAt,?_⟩
  rw [show fderiv ℝ (test f g p ρ y) x = _ from he.fderiv]
  simp [nsmul_eq_mul,arc,radius]
  ring

end Corner.Reflecting
