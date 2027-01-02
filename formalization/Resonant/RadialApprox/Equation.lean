module
public import Resonant.ShellInvariant.Result

@[expose] public noncomputable section
namespace Corner.RadialApprox
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B₀ θ : ℝ} {M : ℕ}

open RefBuild NormalODE Outside
variable {O S K : Set (E N)} {Y : E N → Line} {ρ γ δ : Field N} {i j : ℕ}
  {W F : Coeff N} {T : Collar d} {P : Layout d}
variable {C : Collar ((shell N).mean p)} {B : Layout ((shell N).mean p)}
open ShellInvariant
variable {D : Built v (0 : Field N) R} {η ψ ϕ : Line} {M₀ : ℝ}

lemma coord_lap (hx : x ∈ region C) : Lap C.ρ x = ((N:ℝ)-1)/‖x‖ := by
  have hn := closed_ne (N := N) (x := x) (subset_closure (C.local_info _ hx).1)
  have he : C.ρ =ᶠ[𝓝 x] Harmonic.radius - (fun _ => 1) :=
    ((region_open C).eventually_mem hx).mono fun _ hy => on_radius hy
  have hs : ContDiffAt ℝ 2 Harmonic.radius x := contDiffAt_id.norm ℝ hn
  have hh := Harmonic.norm_lap hn
  rw [Lap,(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,
    hs.laplacian_sub contDiffAt_const,InnerProductSpace.laplacian_const,Pi.zero_apply,sub_zero]
  exact (eq_div_iff (norm_ne_zero_iff.mpr hn)).mpr ((mul_comm _ _).trans hh)

lemma initial_mixed (hd : Geometry ((shell N).mean p))
    (hw : Tube v ((shell N).mean p) (sphere N) C W) (hx : x ∈ region C) (s : ℝ) :
    RefBuild.mixed C.ρ (W 0) x s = ((N:ℝ)-1)/‖x‖ * deriv v.lower s := by
  have he : (fun y => rd (W 0) 1 y s) =ᶠ[𝓝 x] fun _ => deriv v.lower s := by
    filter_upwards [(region_open C).eventually_mem hx] with y hy
    rw [rd,lead hd hw hy,iteratedDeriv_one]
  have hz : gradient (fun _ : E N => deriv v.lower s) x = 0 := by
    apply (InnerProductSpace.toDual ℝ (E N)).injective
    rw [toDual_gradient,fderiv_const_apply,map_zero]
  rw [mixed_eq (coord_smooth C _ hx),coord_lap hx,he.gradient_eq,hz,inner_zero_right,
    mul_zero,add_zero,he.eq_of_nhds]

lemma first (hd : Geometry ((shell N).mean p))
    (hw : Tube v ((shell N).mean p) (sphere N) C W) (hx : x ∈ region C) (s : ℝ) :
    A v.lower (W 1 x) s = ((N:ℝ)-1)/‖x‖ * deriv v.lower s + Lap p x := by
  rw [show A v.lower (W 1 x) = _ from ShellInvariant.step hd hw hx 0]
  simp only [source,cross,ite_true,Finset.range_zero,Finset.sum_empty,sub_zero,
    Pi.add_apply,initial_mixed hd hw hx,coeff]

lemma first_zero (hN : 2 ≤ N) (D : Built v (0 : Field N) R) (hx : x ∈ region D.B.T)
    (s : ℝ) : A v.lower (D.W 1 x) s = ((N:ℝ)-1)/‖x‖ * deriv v.lower s := by
  rw [first (geometry hN) D.inner hx]
  simp [Lap,show (0:Field N) = fun _ => 0 from rfl,InnerProductSpace.laplacian_const]

end Corner.RadialApprox
