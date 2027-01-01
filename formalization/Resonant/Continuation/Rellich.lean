module
public import Resonant.Continuation.Calculus

/-! Dilation identities, obtained by integration by parts on ℝⁿ for
compactly supported functions. -/
public noncomputable section
namespace Corner.UC
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
set_option autoImplicit false

variable {N : ℕ} {u v : Field N}

lemma ibp (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (i : Fin N) : (∫ x, u x * D i v x) = -∫ x, D i u x * v x := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((d_cont hu i).mul hv.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hu.continuous.mul (d_cont hv i)).integrable_of_hasCompactSupport
      (d_compact hc i).mul_left)
    ((hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hu.differentiable (by decide) x) (fun x _ => hv.differentiable (by decide) x)

lemma divergence (y : E N) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    (∫ x, X y u x) = -(N:ℝ) * ∫ x, u x := by
  simp_rw [X_sum]
  rw [integral_finsetSum]
  · simp_rw [ibp (coord_smooth y _) hu hc,dcoord,one_mul]
    simp
  · exact fun i _ => ((coord_smooth (k := 1) y i).continuous.mul (d_cont hu i)
      ).integrable_of_hasCompactSupport (d_compact hc i).mul_left

lemma X_times_sq (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (y x : E N) :
    X y (fun t => v t * u t ^ 2) x =
    X y v x * u x ^ 2 + 2*v x * u x * X y u x := by
  have hd := (hu.differentiable (by decide) x).hasFDerivAt
  have he := (hv.differentiable (by decide) x).hasFDerivAt
  unfold X
  erw [(he.mul (hd.pow 2)).fderiv]
  simp
  ring

lemma scale_integral (y : E N) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hv : ContDiff ℝ 1 v) :
    (∫ x, v x * u x * X y u x) =
      ∫ x, -(X y v x + (N:ℝ)*v x)/2 * u x ^ 2 := by
  have hcs : HasCompactSupport (fun x => u x ^ 2) := by
    simp only [sq]
    exact hc.mul_left
  have h₁ : Integrable (fun x => X y v x * u x ^ 2) :=
    ((X_cont hv y).mul (hu.continuous.pow 2)).integrable_of_hasCompactSupport hcs.mul_left
  have h₂ : Integrable (fun x => v x * u x * X y u x) :=
    ((hv.continuous.mul hu.continuous).mul (X_cont hu y)).integrable_of_hasCompactSupport
      (X_compact hc y).mul_left
  have h₃ : Integrable (fun x => v x * u x ^ 2) :=
    (hv.continuous.mul (hu.continuous.pow 2)).integrable_of_hasCompactSupport hcs.mul_left
  have hh := divergence y (hv.mul (hu.pow 2)) hcs.mul_left
  have he : X y (fun x => v x * u x ^ 2) =
      fun x => X y v x * u x ^ 2 + 2*(v x*u x*X y u x) := by
    ext x
    rw [X_times_sq hu hv]
    ring
  rw [he,integral_add h₁ (h₂.const_mul _),integral_const_mul] at hh
  have he' : (fun x => -(X y v x + (N:ℝ)*v x)/2 * u x ^ 2) =
      fun x => (-1/2:ℝ)*(X y v x*u x ^ 2 + (N:ℝ)*(v x*u x ^ 2)) := by ext; ring
  rw [he',integral_const_mul,integral_add h₁ (h₃.const_mul _),integral_const_mul]
  linarith

lemma potential_integral (y : E N) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hv : ContDiff ℝ 1 v) :
    (∫ x, v x * u x * M y u x) = ∫ x, -(v x + X y v x / 2) * u x ^ 2 := by
  have hcs : HasCompactSupport (fun x => u x ^ 2) := by
    simp only [sq]
    exact hc.mul_left
  have h₁ : Integrable (fun x => v x * u x * X y u x) :=
    ((hv.continuous.mul hu.continuous).mul (X_cont hu y)).integrable_of_hasCompactSupport
      (X_compact hc y).mul_left
  have h₂ : Integrable (fun x => -(X y v x + (N:ℝ)*v x)/2 * u x ^ 2) :=
    ((((X_cont hv y).add (continuous_const.mul hv.continuous)).neg.div_const _).mul
      (hu.continuous.pow 2)).integrable_of_hasCompactSupport hcs.mul_left
  have h₃ : Integrable (fun x => ((N:ℝ)/2-1)*(v x*u x ^ 2)) :=
    ((hv.continuous.mul (hu.continuous.pow 2)).integrable_of_hasCompactSupport
      hcs.mul_left).const_mul _
  have he : (fun x => v x * u x * M y u x) =
      fun x => v x * u x * X y u x + ((N:ℝ)/2-1)*(v x*u x ^ 2) := by ext; unfold M; ring
  rw [he,integral_add h₁ h₃,scale_integral y hu hc hv,← integral_add h₂ h₃]
  congr 1
  ext
  ring

lemma dilation_integral (y : E N) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    (∫ x, u x * (X y u x + (N:ℝ)/2 * u x)) = 0 := by
  have h := scale_integral y hu hc (v := fun _ => 1) contDiff_const
  have hz : X y (fun _ => 1) = 0 := by ext; simp [X]
  simp only [one_mul,hz,Pi.zero_apply,zero_add,mul_one,integral_const_mul] at h
  have he : (fun x => u x * (X y u x + (N:ℝ)/2 * u x)) =
      fun x => u x * X y u x + (N:ℝ)/2 * u x ^ 2 := by ext; ring
  have hi : Integrable (fun x => u x * X y u x) :=
    (hu.continuous.mul (X_cont hu y)).integrable_of_hasCompactSupport hc.mul_right
  rw [he,integral_add hi ((sq_int hu.continuous hc).const_mul _),integral_const_mul,h]
  ring

lemma rellich (y : E N) (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u) :
    (∫ x, Lap u x * M y u x) = 0 := by
  have hm := M_smooth hu y
  have ht (i : Fin N) : (∫ x, D i (D i u) x * M y u x) = 0 := by
    have h := ibp (d_smooth hu i) hm (M_compact hc y) i
    simp_rw [commutation hu] at h
    rw [dilation_integral y (d_smooth hu i) (d_compact hc i)] at h
    exact neg_eq_zero.mp h.symm
  simp_rw [show Lap u = fun x => ∑ i, D i (D i u) x from funext fun _ => lap hu.contDiffAt,
    Finset.sum_mul]
  rw [integral_finsetSum]
  · simp [ht]
  · exact fun i _ => ((d_cont (d_smooth hu i) i).mul hm.continuous
      ).integrable_of_hasCompactSupport (M_compact hc y).mul_left

end Corner.UC
