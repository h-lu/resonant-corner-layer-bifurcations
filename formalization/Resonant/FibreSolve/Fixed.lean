module
public import Resonant.FibreSolve.Step

@[expose] public noncomputable section
namespace Corner.FibreSolve
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Nonlinear Folds Reduce Cluster Away Isolate JetEnergy
open FibreAction FibreBase LogBounds
variable {ι : Type} {R : Regime ι} {N n m k l : ℕ} {B : Base N}
    {β : Weight B} {G : Symmetries B} {U : Family N}
    {v : Normal} {S : Meridian.Scale} {M : Fin l → Cylinder}
    {a b c h t d L K : ℝ} {u w p q : X B} {x y : E n} {T Z : Frame B n}
    {α θ σ : ι → ℝ} {δ : Bool} {W P Q H₀ : ι → X B}
    {F Z₀ : ι → Frame B n} {ξ η : ι → E n}
    {e : ι → Fin n → Packet l} {J : ι → Packet l → X B}
    {r₀ r₁ : ι → Packet l} {I : ι → Set ℝ}
open PacketBounds (Tame)
open BandRank (Minimum)
open FibreTrial (scalar)
open FibreFrame
open FibreSpectrum (Surplus)
open SlowScale (Decides)
open DirectTransfer (embed)
open FibreInverse
variable {D : Solver G} {A : ι → Solver G} {V₀ V₁ V₂ : ι → X B}
    {c₀ : Line} {Φ : E n → ℝ} {Ψ : ι → E n → ℝ}
open FibreEnergy
open BallZero (Fourth)
open FibreGradient (gradient3)
variable {r : ι → ℝ} {p₀ : ι → X B}
open FibreScale
variable {s : ℝ} {V : E n → X B} {Y : ι → E n → X B}


open Metric

lemma square_diff (β : Weight B) (hu : ‖u‖ ≤ b) (hw : ‖w‖ ≤ b) :
    ‖FibreEnergy.source β u - FibreEnergy.source β w‖ ≤ ‖β.square‖ * (2*b) * ‖u-w‖ := by
  rw [FibreEnergy.source,FibreEnergy.source,← mul_sub,sq_sub_sq,mul_assoc]
  refine (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_add_le ..).trans (by rw [two_mul]; exact add_le_add hu hw)

def ball (G : Symmetries B) (D : Solver G) (T : Frame B n) :=
  {w : X B | w ∈ G.fixed ∧ ‖w‖ ≤ radius G D T}

lemma allowed_zero (G : Symmetries B) (D : Solver G) (T : Frame B n) : 0 ∈ ball G D T :=
  ⟨G.fixed.zero_mem,by rw [norm_zero]; exact (radius_pos ..).le⟩

namespace Allowed
variable (H : Allowed G β D T s p)
include H

lemma contract (x : E n) (hu : u ∈ ball G D T) (hw : w ∈ ball G D T) :
    ‖step G β D T s p x u - step G β D T s p x w‖ ≤ 1/2 * ‖u-w‖ := by
  rw [step,step,← solve_sub D (H.arg x hu.1) (H.arg x hw.1),sub_sub_sub_cancel_left,
    ← smul_sub,add_sub_add_right_eq_sub]
  apply (norm_solve ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos H.pos,← mul_assoc,norm_sub_rev]
  refine (mul_le_mul_of_nonneg_left (square_diff β hu.2 hw.2)
    (mul_nonneg (size_nn ..) H.pos.le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right H.lip (norm_nonneg _)

lemma maps (hx : ‖x‖ ≤ 1) : MapsTo (step G β D T s p x) (ball G D T) (ball G D T) := by
  intro w hw
  refine ⟨solve_mem G D _,?_⟩
  have h := H.contract x hw (allowed_zero G D T)
  rw [sub_zero] at h
  refine (norm_le_norm_sub_add _ (step G β D T s p x 0)).trans ?_
  have hw' := hw.2
  have hs := H.start hx
  unfold radius at hw' ⊢
  linarith

lemma fixed : ∃ V : E n → X B, ContinuousOn V (BallZero.disk n) ∧
    ∀ x, ‖x‖ ≤ 1 → V x ∈ ball G D T ∧ V x = step G β D T s p x (V x) := by
  have hc : IsClosed (ball G D T) := G.closed.inter (isClosed_le continuous_norm continuous_const)
  obtain ⟨W,hw,he⟩ := contraction _ hc (allowed_zero G D T) (step G β D T s p)
    (fun _ hx => H.maps (mem_closedBall_zero_iff.mp hx))
    (fun x _ _ hu _ hv => H.contract x hu hv)
    (mul_nonneg (size_nn G D) (norm_nonneg T)) (fun _ _ _ _ _ hw => H.parameter _ _ hw.1)
  exact ⟨W,hw,fun _ hx => he _ (mem_closedBall_zero_iff.mpr hx)⟩

end Allowed

end Corner.FibreSolve
