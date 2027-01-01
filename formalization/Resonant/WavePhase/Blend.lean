module
public import Resonant.WavePhase.Cut

@[expose] public noncomputable section
namespace Corner.WavePhase
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RayPath (State spatial Symbol)
variable {n m : ℕ} {x y p q v w : E n} {r t h C : ℝ} {z : State n} {A : Symbol n}

def linear (z : State n) := ⟪z.1,z.2⟫

lemma lin_reg : ContDiff ℝ ∞ (linear (n := n)) := contDiff_fst.inner ℝ contDiff_snd

lemma lin_spatial (z : State n) : spatial linear z = z.2 := by
  apply ext_inner_right ℝ
  intro v
  rw [RayPath.spatial_eval]
  unfold linear
  rw [(hasFDerivAt_fst.inner ℝ hasFDerivAt_snd).fderiv]
  change ⟪z.1,(0:E n)⟫ + ⟪v,z.2⟫ = _
  rw [inner_zero_right,zero_add,real_inner_comm]

def blend (A : Symbol n) (χ : State n → ℝ) (z : State n) :=
  linear z + χ z * (A.phase z - linear z)

lemma skip {χ : State n → ℝ} (A : Symbol n) (hz : z ∉ tsupport χ) :
    blend A χ =ᶠ[𝓝 z] linear := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
  simp [blend,hy]

lemma spatial_eq {f g : State n → ℝ} (he : f =ᶠ[𝓝 z] g) : spatial f z = spatial g z := by
  rw [RayPath.spatial,RayPath.spatial,he.fderiv_eq]

lemma blend_reg {χ : State n → ℝ} (hc : ContDiff ℝ ∞ χ)
    (h : ∀ z ∈ tsupport χ, A.Near z) : ContDiff ℝ ∞ (blend A χ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ tsupport χ
  · exact lin_reg.contDiffAt.add (hc.contDiffAt.mul
      ((h _ hz).valid.phase_reg.sub lin_reg.contDiffAt))
  exact lin_reg.contDiffAt.congr_of_eventuallyEq (skip A hz)

lemma blend_center {χ : State n → ℝ} (hc : ContDiff ℝ ∞ χ)
    (h : ∀ z ∈ tsupport χ, A.Near z) (p : E n) :
    spatial (blend A χ) (0,p) = p := by
  by_cases hp : (0,p) ∈ tsupport χ
  · have hv := h _ hp
    have ht := hv.valid.phase_reg
    have he := (lin_reg.differentiable (by simp) (0,p)).hasFDerivAt
    have hm := he.add ((hc.differentiable (by simp) (0,p)).hasFDerivAt.mul
      ((ht.differentiableAt (by simp)).hasFDerivAt.sub he))
    apply ext_inner_right ℝ
    intro v
    have h₁ := RayPath.spatial_eval A.phase (0,p) v
    rw [hv.momentum,A.initial_center hv.valid.dir] at h₁
    have h₂ := RayPath.spatial_eval linear (0,p) v
    rw [lin_spatial] at h₂
    rw [RayPath.spatial_eval]
    unfold blend
    erw [hm.fderiv]
    simp [← h₁,← h₂,A.phase_center,show linear (0,p) = 0 by simp [linear]]
  rw [spatial_eq (skip A hp),lin_spatial]

end Corner.WavePhase
