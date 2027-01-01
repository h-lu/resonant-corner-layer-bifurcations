module
public import Resonant.Reference.Distance
public import Resonant.Zoom.Covariance

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}
variable {L : ℝ} {f g : Family N}
open Outside Physical
variable {η χ : Line} {T : Collar d} {z n' : E N}
variable {D : Set (E N)} {H : Coeff N}

lemma foot_deriv (hd : Geometry d) (T : Collar d) (hy : y ∈ d.surface) (e : E N) :
    fderiv ℝ T.π y e = project d y e := by
  have hx : y ∈ region T := (T.near hd hy).self_of_nhds
  have hp := (T.reg_base hd hy).2.differentiableAt (by decide)
  have hr := (T.reg_base hd hy).1.differentiableAt (by decide)
  have hn := (Zoom.normal_inf hd (foot_mem hx)).differentiableAt (by simp)
  have he : T.π + T.ρ • (d.normal ∘ T.π) =ᶠ[𝓝 y] id :=
    (T.near hd hy).mono fun _ hz => (T.local_info _ hz).2.2.2.2.1.symm
  have hf := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) e
  rw [fderiv_add hp (hr.smul (hn.comp _ hp)),fderiv_smul hr (hn.comp _ hp),
    (T.base hd hy).1,zero_smul,zero_add,add_apply,ContinuousLinearMap.smulRight_apply,
    ← inner_gradient_left,normal_distance hd hx,Function.comp_apply,(T.base hd hy).2,
    fderiv_id,ContinuousLinearMap.id_apply] at hf
  exact eq_sub_of_add_eq hf

lemma surface_deriv (hd : Geometry d) (hy : y ∈ d.surface)
    (hp : DifferentiableAt ℝ p y) (hq : DifferentiableAt ℝ q y)
    (he : EqOn p q d.surface) (e : E N) :
    fderiv ℝ p y (project d y e) = fderiv ℝ q y (project d y e) := by
  obtain ⟨T⟩ := collar hd
  have ht : p ∘ T.π =ᶠ[𝓝 y] q ∘ T.π :=
    (T.near hd hy).mono fun _ hz => he (foot_mem (T := T) hz)
  have hm := (T.reg_base hd hy).2.differentiableAt (by decide)
  have h := DFunLike.congr_fun (ht.fderiv_eq (𝕜 := ℝ)) e
  rw [fderiv_comp _ (show DifferentiableAt ℝ p (T.π y) by rwa [(T.base hd hy).2]) hm,
    fderiv_comp _ (show DifferentiableAt ℝ q (T.π y) by rwa [(T.base hd hy).2]) hm,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    foot_deriv hd T hy,(T.base hd hy).2] at h
  exact h

lemma surface_cov (hd : Geometry d) (hp : Smooth d.surface p) (hq : Smooth d.surface q)
    (he : EqOn p q d.surface) (j : ℕ) (v : Fin j → E N) :
    EqOn (fun z => cov d p j z v) (fun z => cov d q j z v) d.surface := by
  induction j with
  | zero => exact he
  | succ j ih =>
    intro y hy
    let w := fun a : Fin j => project d y (v a.succ)
    have hn := Zoom.normal_inf hd hy
    exact surface_deriv hd hy ((Zoom.cov_reg hn (hp _ hy) j w).differentiableAt (by simp))
      ((Zoom.cov_reg hn (hq _ hy) j w).differentiableAt (by simp)) (ih w) (v 0)

lemma surface_norm (hd : Geometry d) (hp : Smooth d.surface p) (hq : Smooth d.surface q)
    (he : EqOn p q d.surface) (hy : y ∈ d.surface) (j : ℕ) :
    covNorm d p j y = covNorm d q j y := by
  unfold covNorm
  congr 1
  exact Finset.sum_congr rfl fun _ _ => congrArg (· ^ 2) (surface_cov hd hp hq he j _ hy)

end Corner.RefBuild
