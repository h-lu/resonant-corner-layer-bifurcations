module
public import Resonant.Reference.Sample
public import Resonant.Outside.Chart
public import Resonant.Zoom.Slice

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

open Outside Physical
variable {T : Collar d} {D : Set (E N)} {W : Coeff N} {l : ℕ}


lemma unit_deriv {ν : E N → E N} (hd : DifferentiableAt ℝ ν x)
    (hn : ∀ᶠ y in 𝓝 x, ‖ν y‖ = 1) (a : E N) :
    ⟪ν x,fderiv ℝ ν x a⟫ = 0 := by
  have he : (fun z => ‖ν z‖^2) =ᶠ[𝓝 x] fun _ => (1:ℝ) := hn.mono fun _ hi => by simp [hi]
  have hh := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) a
  rw [hd.hasFDerivAt.norm_sq.fderiv] at hh
  have hz : 2 * ⟪ν x,fderiv ℝ ν x a⟫ = 0 := by simpa [two_mul] using hh
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

lemma distance_grad {ν π : E N → E N}
    (hr : DifferentiableAt ℝ ρ x) (hp : DifferentiableAt ℝ π x)
    (hd : DifferentiableAt ℝ ν x) (hn : ∀ᶠ y in 𝓝 x, ‖ν y‖ = 1)
    (he : ∀ᶠ y in 𝓝 x, π y + ρ y • ν y = y)
    (ht : ∀ a, ⟪ν x,fderiv ℝ π x a⟫ = 0) :
    gradient ρ x = ν x := by
  apply ext_inner_right ℝ
  intro a
  have he' : π + ρ • ν =ᶠ[𝓝 x] id := he
  have hf := DFunLike.congr_fun (he'.fderiv_eq (𝕜 := ℝ)) a
  rw [fderiv_add hp (hr.smul hd),fderiv_smul hr hd,add_apply,add_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,fderiv_id,ContinuousLinearMap.id_apply] at hf
  have h := congrArg (fun z => ⟪ν x,z⟫) hf
  simp only [inner_add_right,ht,real_inner_smul_right,unit_deriv hd hn,real_inner_self_eq_norm_sq,
    hn.self_of_nhds,mul_zero,zero_add,one_pow,mul_one] at h
  rw [inner_gradient_left]
  exact h

lemma speed_grad (ρ : Field N) (x : E N) : speedSq ρ x = ‖gradient ρ x‖^2 := by
  rw [speedSq,EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by
    simp [df,← inner_gradient_left,axis,EuclideanSpace.inner_single_right]

def region (T : Collar d) := {x | infDist x d.surface < T.R}

lemma region_open (T : Collar d) : IsOpen (region T) :=
  isOpen_lt (continuous_infDist_pt _) continuous_const

lemma coord_smooth (T : Collar d) : Smooth (region T) T.ρ :=
  fun _ hx => (T.local_info _ hx).2.1

lemma foot_mem (hx : x ∈ region T) : T.π x ∈ d.surface := (T.local_info _ hx).2.2.2.1

lemma normal_distance (hd : Geometry d) (hx : x ∈ region T) :
    gradient T.ρ x = d.normal (T.π x) := by
  have hp := (T.local_info x hx).2.2.1.differentiableAt (by simp)
  have hn := (Zoom.normal_inf hd (foot_mem hx)).differentiableAt (by simp)
  refine distance_grad (π := T.π) (ν := d.normal ∘ T.π)
    ((coord_smooth T x hx).differentiableAt (by simp)) hp (hn.comp x hp)
    (((region_open T).eventually_mem hx).mono fun _ hz => normal_norm hd (foot_mem hz))
    (((region_open T).eventually_mem hx).mono fun _ hz =>
      (T.local_info _ hz).2.2.2.2.1.symm) ?_
  intro a
  rw [Function.comp_apply,Data.normal,real_inner_smul_left,inner_gradient_left,T.tangent hd hx,
    mul_zero]

lemma coord_unit (hd : Geometry d) (hx : x ∈ region T) : speedSq T.ρ x = 1 := by
  rw [speed_grad,normal_distance hd hx,normal_norm hd (foot_mem hx),one_pow]


lemma atR_mem (hd : Geometry d) (hy : y ∈ d.surface) (ht : |t| < T.R) :
    d.atR y t ∈ region T := by
  exact (infDist_le_dist_of_mem hy).trans_lt ((tube_distance hd hy _).trans_lt ht)

lemma atR_smooth (hd : Geometry d) (hy : y ∈ d.surface) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun z : E N × ℝ => d.atR z.1 z.2) (y,s) :=
  contDiffAt_fst.add (contDiffAt_snd.smul ((Zoom.normal_inf hd hy).comp (f := Prod.fst) (y,s) contDiffAt_fst))

lemma normal_gap (hd : Geometry d) (hy : y ∈ d.surface) :
    fderiv ℝ d.q y (d.normal y) = d.κ y := by
  rw [← inner_gradient_left,Data.normal,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have hn := hd.positive _ hy
  change (d.κ y)⁻¹ * d.κ y ^ 2 = _
  rw [sq,inv_mul_cancel_left₀ hn.ne']

lemma coord_zero (hd : Geometry d) (hx : x ∈ region T) : T.ρ x = 0 ↔ x ∈ d.surface := by
  refine ⟨fun h => ?_,fun hx => (T.base hd hx).1⟩
  have he := (T.local_info _ hx).2.2.2.2.1
  simp only [Data.atR,h,zero_smul,add_zero] at he
  exact he.symm ▸ foot_mem hx

lemma radius_lt (hx : x ∈ region T) : |T.ρ x| < T.R :=
  (T.local_info _ hx).2.2.2.2.2.1.trans_lt hx

end Corner.RefBuild
