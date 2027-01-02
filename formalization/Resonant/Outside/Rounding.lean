module
public import Resonant.Outside.Patch

/-! The positive regularization of the absolute gap. The second
derivative formula is obtained from its square, on the actual domain. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}
variable {f g m : Field N} {η : ℝ} {a e : E N}

lemma lap_square (hf : ContDiffAt ℝ 2 f x) :
    Lap (f * f) x = 2*f x * Lap f x + 2*‖gradient f x‖^2 := by
  erw [UC.lap (u := f * f) (hf.mul hf),UC.lap hf,← real_inner_self_eq_norm_sq,inner_eq,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : UC.D i (f*f) =ᶠ[𝓝 x] fun y => 2*f y*UC.D i f y := by
    filter_upwards [hf.eventually (by decide)] with y hy
    have hd := hy.differentiableAt (by decide)
    exact (UC.d_mul i hd hd).trans (by ring)
  have he' : UC.D i (UC.D i (f*f)) x =
      UC.D i (fun y => 2*f y*UC.D i f y) x := congrArg (fun L : E N →L[ℝ] ℝ => L (UC.basis i)) (he.fderiv_eq (𝕜 := ℝ))
  have hd := hf.differentiableAt (by decide)
  rw [he',UC.d_mul i (u := fun z => 2*f z) ((differentiableAt_const (2:ℝ)).mul hd)
    ((Physical.d_smooth i hf).differentiableAt (by decide)),
    UC.d_mul i (differentiableAt_const (2:ℝ)) hd,← d_eq]
  have hz : UC.D i (fun _ : E N => (2:ℝ)) x = 0 := by simp [UC.D]
  rw [hz]
  ring

def rounded (h : ℝ) (g : Field N) (x : E N) := Real.sqrt (h^2+(g x)^2)

namespace rounded
variable (hh : 0 < h)

lemma square (h : ℝ) (g : Field N) : rounded h g * rounded h g = (fun _ => h^2) + g*g := by
  funext x
  simp only [Pi.add_apply,Pi.mul_apply,rounded,← sq]
  exact Real.sq_sqrt (by positivity)

lemma sq_val (h : ℝ) (g : Field N) (x : E N) : rounded h g x ^ 2 = h^2+(g x)^2 :=
  Real.sq_sqrt (by positivity)

lemma abs_le (h : ℝ) (g : Field N) (x : E N) : |g x| ≤ rounded h g x := by
  rw [rounded,Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
  exact le_add_of_nonneg_left (sq_nonneg _)

include hh
lemma le (g : Field N) (x : E N) : h ≤ rounded h g x := by
  rw [rounded,Real.le_sqrt hh.le (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma pos (g : Field N) (x : E N) : 0 < rounded h g x := hh.trans_le (le hh g x)

lemma upper (g : Field N) (x : E N) : rounded h g x ≤ h+|g x| := by
  rw [rounded,Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [sq_abs (g x),mul_nonneg hh.le (abs_nonneg (g x))]⟩

lemma reg (hg : ContDiffAt ℝ 2 g x) : ContDiffAt ℝ 2 (rounded h g) x :=
  (contDiffAt_const.add (hg.pow 2)).sqrt (by dsimp; positivity)

lemma deriv (hg : ContDiffAt ℝ 2 g x) (e : E N) :
    fderiv ℝ (rounded h g) x e = g x/rounded h g x * fderiv ℝ g x e := by
  have hd := hg.differentiableAt (by decide)
  have hr := (reg hh hg).differentiableAt (by decide)
  have he := congrArg (fun u : Field N => fderiv ℝ u x e) (square h g)
  rw [fderiv_mul hr hr,fderiv_add (differentiableAt_const (h^2)) (show DifferentiableAt ℝ (g*g) x from hd.mul hd),
    fderiv_mul hd hd] at he
  simp at he
  have hp := pos hh g x
  field_simp
  linarith

lemma classical (hg : ClassicalField d g) : ClassicalField d (rounded h g) := by
  refine ⟨fun _ hx => reg hh (hg.1 _ hx),fun x hx e he => ?_⟩
  rw [deriv hh (hg.1 _ (frontier_subset_closure hx)),hg.2 x hx e he,mul_zero]

lemma grad (hg : ContDiffAt ℝ 2 g x) :
    gradient (rounded h g) x = (g x/rounded h g x) • gradient g x := by
  apply ext_inner_right ℝ
  intro e
  rw [real_inner_smul_left,inner_gradient_left,inner_gradient_left,deriv hh hg]

lemma lap (hg : ContDiffAt ℝ 2 g x) :
    Lap (rounded h g) x = h^2 * ‖gradient g x‖^2 / (rounded h g x)^3 +
      (g x/rounded h g x)*Lap g x := by
  have he := congrArg (fun u : Field N => Lap u x) (square h g)
  have hc : ContDiffAt ℝ 2 (fun _ : E N => h^2) x := contDiffAt_const
  rw [lap_square (reg hh hg),grad hh hg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at he
  have ha : Lap ((fun _ : E N => h^2) + g*g) x = Lap (g*g) x := by
    rw [Lap,hc.laplacian_add (show ContDiffAt ℝ 2 (g*g) x from hg.mul hg),InnerProductSpace.laplacian_const,Pi.zero_apply,zero_add]
    rfl
  rw [ha,lap_square hg] at he
  have hp := pos hh g x
  field_simp at he ⊢
  linear_combination he + ‖gradient g x‖^2 * (sq_val h g x)

end rounded
end Corner.Outside
