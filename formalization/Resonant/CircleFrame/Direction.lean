module
public import Resonant.CircleFrame.Line

@[expose] public noncomputable section
namespace Corner.CircleFrame
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
variable {θ φ ρ₀ ν : E 1} {z w₀ : E 2} {R : ℝ}

def plane : ℂ ≃ₗᵢ[ℝ] E 2 := Complex.orthonormalBasisOneI.repr
def dir (θ : E 1) := plane (phase (line θ))
def perp (θ : E 1) := plane (Complex.I * phase (line θ))

lemma norm_dir (θ : E 1) : ‖dir θ‖ = 1 := by
  rw [dir,plane.norm_map,Orbit.phase_norm]

lemma norm_perp (θ : E 1) : ‖perp θ‖ = 1 := by
  rw [perp,plane.norm_map,norm_mul,Complex.norm_I,Orbit.phase_norm,one_mul]

lemma orthogonal (θ : E 1) : ⟪perp θ,dir θ⟫ = 0 := by
  rw [dir,perp,plane.inner_map_map]
  rw [real_inner_comm]
  exact real_inner_I_smul_self ℂ (phase (line θ))

lemma value (t : ℝ) : phase t = circleMap 0 1 t := by
  simp [circleMap,phase,mul_comm Complex.I]

lemma periodic : Function.Periodic dir shift := by
  intro θ
  rw [dir,dir,shift,map_add,line.apply_symm_apply,value,value]
  exact congrArg plane (periodic_circleMap 0 1 _)

lemma one (h : Fundamental θ) (h' : Fundamental φ) (he : dir θ = dir φ) : θ = φ := by
  apply line.injective
  apply injOn_circleMap_of_abs_sub_le' (c := 0) (R := 1) one_ne_zero
    (show period - 0 ≤ 2*Real.pi by simp [period]) ((domain θ).mp h) ((domain φ).mp h')
  rw [← value,← value]
  exact plane.injective he

lemma every (x : E 2) : ∃ θ, Fundamental θ ∧ ‖x‖ • dir θ = x := by
  let z := plane.symm x
  let a := z.arg
  have hp := Meridian.positive
  let θ := line.symm (toIcoMod hp 0 a)
  refine ⟨θ,(domain θ).mpr ?_,?_⟩
  · rw [show line θ = _ from line.apply_symm_apply _]
    exact toIcoMod_mem_Ico' hp _
  · have he : phase (line θ) = phase a := by
      rw [show line θ = _ from line.apply_symm_apply _,value,value]
      exact (periodic_circleMap 0 1).sub_zsmul_eq _
    rw [dir,he,← map_smul,← show ‖z‖ = ‖x‖ from plane.symm.norm_map _]
    have hz : ‖z‖ • phase a = z := by
      simp [a,phase,Complex.real_smul,mul_comm Complex.I]
    rw [hz]
    exact plane.apply_symm_apply _

end Corner.CircleFrame
