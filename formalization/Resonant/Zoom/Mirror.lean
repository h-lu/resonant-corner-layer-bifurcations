module
public import Resonant.Zoom.Transform

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


lemma lap_norm2 (x : E N) : Lap (fun z => ‖z‖^2) x = 2*N := by
  have he : fderiv ℝ (fun z : E N => ‖z‖^2) = (2:ℝ) • innerSL ℝ := by
    ext y v
    simp
  rw [lap_hess]
  have hh (i : Fin N) : Hess (fun z => ‖z‖^2) x (standard i) (standard i) = 2 := by
    rw [Hess,he,ContinuousLinearMap.fderiv]
    change 2 * ⟪standard i,standard i⟫ = 2
    simp [standard]
  simp [hh,mul_comm]

def parabola (r : ℝ) := 4*r - r^2

def target (f g : Field N) (A : ℝ) (z : E N × E N) :=
  f z.1 - g z.2 - A * parabola (dist z.1 z.2)

lemma mirror_dist (he : ‖e‖ = 1) (hr : 0 < r) (hxy : x-y = r • e) :
    ∀ᶠ z in 𝓝 (0 : E N), dist (x+z) (y+R e z) = r + 2 * height e z := by
  have ht : Tendsto (fun z => r + 2 * height e z) (𝓝 0) (𝓝 r) := by
    simpa using (show Continuous (fun z => r + 2 * height e z) by fun_prop).tendsto 0
  filter_upwards [ht.eventually (Ioi_mem_nhds hr)] with z hz
  rw [dist_eq_norm,reflect_eq he,
    show x + z - (y + (z - (2*height e z) • e)) = x-y + (2*height e z) • e by abel,
    hxy,← add_smul,norm_smul,Real.norm_eq_abs,he,mul_one,abs_of_pos hz]

lemma mirror_max {A : ℝ} (h : IsLocalMax (target f g A) (x,y))
    (hne : x ≠ y) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g y) :
    Lap f x - Lap g y + 8 * A ≤ 0 := by
  let r := ‖x-y‖
  let e := r⁻¹ • (x-y)
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have he : ‖e‖ = 1 := by
    rw [show e = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have hxy : x-y = r • e := (smul_inv_smul₀ hr.ne' _).symm
  let F := fun z => f (x+z)
  let G := fun z => g (y+R e z)
  let P := fun z => parabola (r+2*height e z)
  have hF : ContDiffAt ℝ 2 F 0 := (show ContDiffAt ℝ 2 f (x+0) by simpa).comp _
    (contDiffAt_const.add contDiffAt_id)
  have hG : ContDiffAt ℝ 2 G 0 := (show ContDiffAt ℝ 2 g (y+R e 0) by simpa).comp (f := fun z => y+R e z) 0
    (contDiffAt_const.add (R e).contDiff.contDiffAt)
  have hP : ContDiffAt ℝ 2 P 0 := by
    have hc : ContDiffAt ℝ 2 (fun z => r+2*height e z) 0 :=
      contDiffAt_const.add (contDiffAt_const.mul (height e).contDiff.contDiffAt)
    exact (contDiffAt_const.mul hc).sub (hc.pow 2)
  have hm : IsLocalMax (fun z => F z - G z - A * P z) 0 := by
    have ht : Tendsto (fun z => (x+z,y+R e z)) (𝓝 0) (𝓝 (x,y)) := by
      simpa using (show Continuous (fun z => (x+z,y+R e z)) by fun_prop).tendsto 0
    filter_upwards [ht.eventually h,mirror_dist he hr hxy] with z hz hd
    simpa [target,F,G,P,hd,dist_eq_norm,r] using hz
  have hl := lap_nonpos ((hF.sub hG).sub (contDiffAt_const.mul hP)) hm
  rw [lap_sub (hF.sub hG) (contDiffAt_const.mul hP),lap_sub hF hG,lap_mul _ hP,
    show Lap F 0 = Lap f x by simp [F,lap_translate],
    show Lap G 0 = Lap g y from lap_affine (R e) hg,
    show Lap P 0 = -8 from lap_parabola e he r] at hl
  linarith

end Corner.Zoom

