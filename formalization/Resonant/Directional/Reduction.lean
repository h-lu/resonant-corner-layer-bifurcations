module
public import Resonant.Directional.Through

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Turning
variable {ι : Type} {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
  {H : ℕ → ℝ} {J : ℕ → ℕ} {Φ : ℕ → Family N} {Ψ : ℕ → FieldsW N} {f : ℕ → ι → RealPath N}
  {χ₀ : ℕ → ScalarChart N} {F₀ : ℕ → ℝ → ℂ → ℂ} {K T β p L A₀ q c : ℝ}

theorem jointReduction (B : Base N) (hv : Calibrated v) (hl : Label B.d D)
    (hu : Reference v B.d D U) (hi : Isolated B.d U H L A₀ 1) :
    JointScalarReduction B.d D U H L A₀ := by
  obtain ⟨c,J,hp⟩ := prepare B hv hl hu hi
  obtain ⟨K,hK⟩ := (RealBounds.fixed_paths hp hv hl hu).exists
  obtain ⟨T,hT,h⟩ := (hK.and (eventually_gt_atTop 0)).exists
  obtain ⟨β,⟨m,hm,hb⟩,hβ⟩ := (hT.and (eventually_gt_atTop (A₀+5*K))).exists
  refine ⟨m+1,by linarith,fun M θ ho h₁ => ?_⟩
  filter_upwards [hb M θ ho h₁] with A ha
  filter_upwards [ha,eventually_gt_atTop (0:ℝ)] with p he hp'
  obtain ⟨q,Φ,Ψ,s,hs⟩ := he
  exact ⟨T,h,by linarith,charts B U H J K Φ Ψ,H,hs,through s hp' hβ⟩
end Corner.Directional
