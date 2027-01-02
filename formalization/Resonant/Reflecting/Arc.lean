module
public import Resonant.Travel.Commutator
public import Resonant.Zoom.Mirror

@[expose] public noncomputable section
namespace Corner.Reflecting
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}

def arc (ρ r : ℝ) := 4*ρ*r - r^2

lemma arc_lower (hr : 0 ≤ r) (hs : r ≤ ρ) : 3*ρ*r ≤ arc ρ r := by
  unfold arc
  nlinarith

lemma arc_upper (hr : 0 ≤ r) (hs : r ≤ ρ) : arc ρ r ≤ 4*ρ^2 := by
  unfold arc
  nlinarith

def curve (ρ r : ℝ) (a : E N) (z : E N) := arc ρ (r+2*height a z)

lemma curve_zero (ρ r : ℝ) (a : E N) : curve ρ r a 0 = arc ρ r := by simp [curve]

lemma curve_smooth (ρ r : ℝ) (a : E N) : ContDiff ℝ 2 (curve ρ r a) := by
  unfold curve arc
  fun_prop

lemma lap_arc (e : E N) (he : ‖e‖ = 1) (ρ r : ℝ) :
    Lap (fun z => 4 * ρ * (r+2*height e z) - (r+2*height e z)^2) x = -8 := by
  let l : E N →L[ℝ] ℝ := (2:ℝ) • height e
  let p : Field N := fun z => r+l z
  have hp : ContDiffAt ℝ 2 p x := contDiffAt_const.add l.contDiff.contDiffAt
  have hd : gradient p x = (2:ℝ) • e := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left,(l.hasFDerivAt.const_add r).fderiv,real_inner_smul_left]
    rfl
  have hz : Lap p x = 0 := Zoom.lap_linear l r
  change Lap (fun z => 4*ρ*p z - (p z)^2) x = _
  rw [Zoom.lap_sub (contDiffAt_const.mul hp) (hp.pow 2),Zoom.lap_mul _ hp,
    show (fun z => (p z)^2) = p*p by ext z; simp [sq],Outside.lap_square hp,hz,hd,
    norm_smul,he]
  norm_num


lemma curve_lap (ha : ‖a‖ = 1) (ρ r : ℝ) : Lap (curve ρ r a) 0 = -8 :=
  lap_arc a ha ρ r

lemma curve_grad (ha : ‖a‖ = 1) (hr : 0 ≤ r) (hs : r ≤ ρ) :
    ‖fderiv ℝ (curve ρ r a) 0‖ ≤ 8*ρ := by
  let l : E N →L[ℝ] ℝ := (2:ℝ) • height a
  let h : Field N := fun z => r + l z
  have hd := (l.hasFDerivAt (x := 0)).const_add r
  have he : fderiv ℝ (curve ρ r a) 0 = (4*ρ-2*r) • l := by
    change fderiv ℝ (fun z => 4*ρ*h z - (h z)^2) 0 = _
    erw [((hd.const_mul (4*ρ)).sub (hd.pow 2)).fderiv]
    apply ContinuousLinearMap.ext
    intro v
    simp [nsmul_eq_mul]
    ring
  rw [he,norm_smul,Real.norm_of_nonneg (by linarith),show l = (2:ℝ) • height a from rfl,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hh : ‖height a‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖⟪a,z⟫‖ ≤ _
    simpa only [ha] using norm_inner_le_norm (𝕜 := ℝ) a z
  nlinarith [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 4*ρ - 2*r)]

end Corner.Reflecting
