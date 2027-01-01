module
public import Resonant.EndCriteria.Law
public import Resonant.CubicDecay.Plane
public import Resonant.Polarization.Bound

@[expose] public noncomputable section
namespace Corner.RadialJet
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
open LogBounds (ref)
variable {F₀ : ι → Frame B k} {M₀ : ι → MatrixR k} {l : ι → Cluster.Levels k}
  {d : ℝ}

open CenterMotion
variable {M' : ℕ} {θ H T' J' L' P A' : ℝ}
    {ν₀ : Normal} {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling}
    {P₃ : Feet N 1} {e₁ : ι → Fin k → Packet 1} {n₁ m₁ : ι → ℕ}
open LayerMatch
variable {tor : Bool} {o j l' : ℕ} {J₀ : E k →L[ℝ] E k}
    {E₀ : E k → ℝ} {F : E k → E k} {B₁ B₂ : ι → ℝ}
open RayEnergy
variable {Φ Φ' : E k → ℝ} {F' : E k → E k}

def profile (b : ℝ) (ξ : E k) : ℝ := b * (‖ξ‖^2)^2

def radial (b : ℝ) (ξ : E k) : E k := (4*b*‖ξ‖^2) • ξ

lemma smooth (b : ℝ) : ContDiff ℝ ∞ (profile (k := k) b) :=
  contDiff_const.mul (contDiff_norm_sq ℝ |>.pow 2)

lemma smooth_radial (b : ℝ) : ContDiff ℝ ∞ (radial (k := k) b) :=
  (contDiff_const.mul (contDiff_norm_sq ℝ)).smul contDiff_id

lemma profile_grad (b : ℝ) : gradient (profile (k := k) b) = radial b := by
  ext1 x
  apply ext_inner_right ℝ
  intro y
  have hx := hasStrictFDerivAt_norm_sq x
  rw [inner_gradient_left, show fderiv ℝ (profile b) x = _ from
    ((hx.hasFDerivAt.pow 2).const_mul b).fderiv]
  simp [radial,real_inner_smul_left]
  ring

lemma along (b : ℝ) (ξ : E k) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => profile b (t • ξ)) 0 / n.factorial =
      if n = 4 then b*‖ξ‖^4 else 0 := by
  have he : (fun t : ℝ => profile b (t • ξ)) = fun t : ℝ => b*‖ξ‖^4*t^4 := by
    ext t
    rw [profile,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  rw [he,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst n
    field_simp
  · simp

lemma norm_gradient (hf : ContDiffAt ℝ ∞ Φ ξ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (gradient Φ) ξ‖ =
      ‖iteratedFDeriv ℝ (n+1) Φ ξ‖ := by
  let D := (InnerProductSpace.toDual ℝ (E k)).symm.toLinearIsometry
  have hd := hf.fderiv_right (m := ∞) (by simp)
  change ‖iteratedFDeriv ℝ n (D ∘ fderiv ℝ Φ) ξ‖ = _
  rw [D.norm_iteratedFDeriv_comp_left hd (by simp),norm_iteratedFDeriv_fderiv]


lemma gradient_sub (hf : ContDiffAt ℝ ∞ Φ ξ) (hg : ContDiffAt ℝ ∞ Φ' ξ) :
    gradient (Φ - Φ') ξ = gradient Φ ξ - gradient Φ' ξ := by
  unfold gradient
  rw [fderiv_sub (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),map_sub]

lemma estimate (hf : ContDiffAt ℝ ∞ Φ 0) (hg : ContDiffAt ℝ ∞ Φ' 0)
    (hn : n+1 ≤ 4) (hε : 0 ≤ ε)
    (h : ∀ x : E k, ‖x‖ ≤ 1 →
      |iteratedDeriv (n+1) (fun t : ℝ => Φ (t • x)) 0 / (n+1).factorial -
        iteratedDeriv (n+1) (fun t : ℝ => Φ' (t • x)) 0 / (n+1).factorial| ≤ ε) :
    ‖iteratedFDeriv ℝ n (gradient (Φ - Φ')) 0‖ ≤ 4096 * (ε * (n+1).factorial) := by
  rw [norm_gradient (Φ := Φ - Φ') (hf.sub hg)]
  refine Polarization.bound hn (Polarization.invariant ((hf.sub hg).of_le (by simp)))
    (by positivity) (fun x hx => ?_)
  have hh := h x hx
  rw [← sub_div,abs_div,abs_of_pos (show 0 < ((n+1).factorial:ℝ) by positivity),
    div_le_iff₀ (by positivity),Polarization.ray hf,Polarization.ray hg] at hh
  rw [iteratedFDeriv_sub_apply (hf.of_le (by simp)) (hg.of_le (by simp)),_root_.sub_apply]
  exact hh


end Corner.RadialJet
