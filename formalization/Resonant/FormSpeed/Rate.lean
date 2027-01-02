module
public import Resonant.FormSpeed.Derivative

@[expose] public noncomputable section
namespace Corner.FormSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip
variable {p : Plane} {i₀ j₀ : Axis}

open Rayleigh Doublet
open scoped BoundedContinuousFunction
variable {F G : ℝ → Strip.Field} {g f : Wave} {Y Y₁ Y₂ : H} {d z x : ℝ}
  {p₁ : Ripple.Window v M} {X₀ : ℂ × ℂ}


def slope (S : Scale) (M : Cylinder) (i j : Axis) (h : ℝ) (p : Plane) :=
  (h / (FlatForm.wt h i * FlatForm.wt h j)) * dot (fun s => Strip.correction S M s i j) h p

lemma scaled {A : Strip.Field} (hg : Good A) (c : ℝ) : Good (fun p => c*A p) := by
  have he : coeffFn (fun p => c*A p) = fun p => (c:ℂ) * coeffFn A p := by
    funext p
    simp only [coeffFn,Complex.ofReal_mul]
  rw [Good,he]
  exact MemLp.const_mul hg _

lemma scale_mult {A : Strip.Field} (hg : Good A) (c : ℝ) (Y : H) :
    mult (fun p => c*A p) Y = (c:ℂ) • mult A Y := by
  apply Lp.ext
  filter_upwards [(scaled hg c).mult_ae Y,hg.mult_ae Y,Lp.coeFn_smul (c:ℂ) (mult A Y)] with p hp hq he
  rw [hp,he,Pi.smul_apply,hq,smul_eq_mul,Complex.ofReal_mul,mul_assoc]

lemma slope_good (hd : ∀ᶠ t in 𝓝 h, OpTime.Regular M t) (S : Scale) (i j : Axis) :
    Good (slope S M i j h) :=
  scaled (local_derivative (OpTime.local_correction hd S i j)).1 _

lemma pair (hd : ∀ᶠ t in 𝓝 h, OpTime.Regular M t) (i j : Axis) (u : graph S.A) :
    h * energy (entry S (dot (fun s => Strip.correction S M s i j) h) i j) u =
      (⟪jet S h i u,mult (slope S M i j h) (jet S h j u)⟫_ℂ).re := by
  have hg := (local_derivative (OpTime.local_correction hd S i j)).1
  have hh := hd.self_of_nhds.hp
  have hx := mul_pos (Shear.wt_pos hh i) (Shear.wt_pos hh j)
  have he : (FlatForm.wt h i:ℂ) * ((FlatForm.wt h j:ℂ) *
      ((h / (FlatForm.wt h i * FlatForm.wt h j):ℝ):ℂ)) = h := by
    rw [← mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul,mul_div_cancel₀ _ hx.ne']
  unfold slope
  rw [energy,entry_pair,Doublet.jet,Doublet.jet,smul_apply,smul_apply,map_smul,
    scale_mult hg,inner_smul_left,inner_smul_right,inner_smul_right,Complex.conj_ofReal,
    ← mul_assoc _ ((h / (FlatForm.wt h i * FlatForm.wt h j):ℝ):ℂ),← mul_assoc,he,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]


end Corner.FormSpeed
