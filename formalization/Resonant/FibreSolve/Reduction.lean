module
public import Resonant.FibreSolve.Response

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
open FibreGradient (mixed)


def reduced (β : Weight B) (c s : ℝ) (T : Frame B n) (x : E n) (w : X B) :=
  s⁻¹ • s⁻¹ • (x - dual β c T w)

lemma scaled (hh : 0 < h) (he : ∀ x, Acts h u (T x) (β.density * Z x))
    (hw : Penal β h c u T w (load β T s p x w)) :
    x - dual β c T w =
      s • dual β c T (FibreEnergy.source β w) + s • s • dual β c T p +
      dual β c Z w + gram β c T (dual β c T w - x) := by
  have ht := tested hh he hw
  rw [load,map_sub,map_smul,map_add,map_smul,smul_add] at ht
  rw [map_sub,gram_apply β c T x]
  conv_lhs => rhs; rw [ht]
  unfold FibreScale.gram
  abel

lemma quadratic (s : ℝ) (β : Weight B) (T : Frame B n) (x : E n) (w : X B) :
    s⁻¹ • FibreEnergy.source β w = s⁻¹ • FibreEnergy.source β (T x) -
      mixed β (T x + w) (defect T s x w) := by
  rw [defect,FibreGradient.mix_comm,FibreGradient.mix_smul,FibreGradient.mix_comm,
    mixed,← sq_sub_sq,mul_sub,smul_sub,FibreEnergy.source,FibreEnergy.source]
  abel

lemma dual_scale (β : Weight B) (c s : ℝ) (T : Frame B n) (w : X B) :
    s • dual β c T w = dual β c (s • T) w := by
  rw [dual,dual,map_smul,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,smul_comm]

lemma identity (hh : 0 < h) (hs : 0 < s) (he : ∀ x, Acts h u (T x) (β.density * Z x))
    (hw : Penal β h c u T w (load β T s p x w)) :
    reduced β c s T x w =
      s⁻¹ • gradient2 β c T x -
      dual β c T (mixed β (T x+w) (defect T s x w)) + dual β c T p +
      dual β c (s⁻¹ • s⁻¹ • Z) w + (s⁻¹ • s⁻¹ • gram β c T) (dual β c T w - x) := by
  rw [reduced,scaled hh he hw]
  simp only [smul_add,inv_smul_smul₀ hs.ne',ContinuousLinearMap.smul_apply]
  rw [← map_smul,quadratic s,map_sub,map_smul,gradient2,← dual_scale,← dual_scale]

end Corner.FibreSolve
