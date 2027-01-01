module
public import Corner.Zonal

@[expose] public noncomputable section
namespace Corner.Shell
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}

lemma surface : (shell N).surface = sphere N := by
  ext x
  change (x ∈ (shell N).closed ∧ ‖x‖ - 1 = 0) ↔ ‖x‖ = 1
  exact ⟨fun hx => sub_eq_zero.mp hx.2, fun hx =>
    ⟨subset_closure (show 1/2 < ‖x‖ ∧ ‖x‖ < 3/2 by rw [hx]; norm_num),sub_eq_zero.mpr hx⟩⟩

lemma unit_iff : x ∈ sphere N ↔ ‖x‖ = 1 := Iff.rfl

lemma unit_ne (hx : x ∈ sphere N) : x ≠ 0 := norm_ne_zero_iff.mp
  ((unit_iff.mp hx).trans_ne one_ne_zero)

lemma gradient_radial (hx : x ≠ 0) (a : ℝ) :
    gradient (fun x : E N => ‖x‖ - a) x = ‖x‖⁻¹ • x := by
  have hd : DifferentiableAt ℝ (fun y : E N => ‖y‖) x :=
    differentiableAt_fun_id.norm ℝ hx
  have he := fderiv_fun_pow 2 hd
  rw [fderiv_norm_sq_apply] at he
  apply (InnerProductSpace.toDual ℝ (E N)).injective
  rw [toDual_gradient,fderiv_sub_const,map_smul]
  ext y
  have eq := DFunLike.congr_fun he y
  simp [two_smul] at eq
  simp
  field_simp
  linarith

lemma kappa (hx : x ∈ sphere N) : (shell N).κ x = 1 := by
  change ‖gradient (fun z : E N => ‖z‖ - 1) x‖ = 1
  rw [gradient_radial (unit_ne hx),unit_iff.mp hx,inv_one,one_smul,unit_iff.mp hx]

lemma normal (hx : x ∈ sphere N) : (shell N).normal x = x := by
  unfold Data.normal
  rw [kappa hx,inv_one,one_smul]
  change gradient (fun z : E N => ‖z‖ - 1) x = x
  rw [gradient_radial (unit_ne hx),unit_iff.mp hx,inv_one,one_smul]

lemma atR (hx : x ∈ sphere N) (r : ℝ) : (shell N).atR x r = (1+r) • x := by
  rw [Data.atR,normal hx,add_smul,one_smul]

end Corner.Shell
