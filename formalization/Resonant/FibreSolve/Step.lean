module
public import Resonant.FibreSolve.Contraction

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


def radius (G : Symmetries B) (D : Solver G) (T : Frame B n) :=
  2 * (size G D * ‖T‖ + 1)

lemma radius_pos (G : Symmetries B) (D : Solver G) (T : Frame B n) : 0 < radius G D T := by
  unfold radius
  have := size_nn G D
  positivity

def step (G : Symmetries B) (β : Weight B) (D : Solver G) (T : Frame B n)
    (s : ℝ) (p : X B) (x : E n) (w : X B) :=
  solve G D (T x - s • (FibreEnergy.source β w + s • p))

structure Allowed (G : Symmetries B) (β : Weight B) (D : Solver G)
    (T : Frame B n) (s : ℝ) (p : X B) : Prop where
  range : ∀ x, T x ∈ G.fixed
  weight : β.vec ∈ G.fixed
  rhs : p ∈ G.fixed
  unit : ‖p‖ ≤ 1
  pos : 0 < s
  center : size G D * (s*s) ≤ 1
  lip : size G D * s * (‖β.square‖ * (2 * radius G D T)) ≤ 1/2

namespace Allowed
variable (H : Allowed G β D T s p)
include H

lemma arg (x : E n) (hw : w ∈ G.fixed) :
    T x - s • (FibreEnergy.source β w + s • p) ∈ G.fixed :=
  G.fixed.sub_mem (H.range x)
    (G.fixed.smul_mem _ (G.fixed.add_mem (source_fixed H.weight hw) (G.fixed.smul_mem _ H.rhs)))

lemma parameter (x y : E n) (hw : w ∈ G.fixed) :
    ‖step G β D T s p x w - step G β D T s p y w‖ ≤ size G D * ‖T‖ * ‖x-y‖ := by
  rw [step,step,← solve_sub D (H.arg x hw) (H.arg y hw),sub_sub_sub_cancel_right,
    ← map_sub,mul_assoc]
  exact (norm_solve ..).trans (mul_le_mul_of_nonneg_left (T.le_opNorm _) (size_nn ..))

lemma start (hx : ‖x‖ ≤ 1) :
    ‖step G β D T s p x 0‖ ≤ size G D * ‖T‖ + 1 := by
  simp only [step,FibreEnergy.source,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,zero_add]
  apply (norm_solve ..).trans
  refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (size_nn ..)).trans ?_
  rw [mul_add,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos H.pos]
  refine add_le_add (mul_le_mul_of_nonneg_left
    ((T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)) (size_nn ..)) ?_
  rw [← mul_assoc s,← mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg (size_nn ..) (mul_self_nonneg _)) H.unit).trans H.center

end Allowed

end Corner.FibreSolve
