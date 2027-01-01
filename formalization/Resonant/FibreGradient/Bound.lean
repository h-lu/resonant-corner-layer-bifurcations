module
public import Resonant.FibreGradient.Derivative

@[expose] public noncomputable section
namespace Corner.FibreGradient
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


lemma third (H : Fourth Φ) (x : E n) :
    iteratedFDeriv ℝ 3 (gradient Φ) 0 (fun _ => x) = (6 : ℝ) • gradient Φ x := by
  have hc (s : ℝ) : HasDerivAt (fun t : ℝ => t • x) x s := by
    simpa using (hasDerivAt_id' s).smul_const x
  have h := Directional.along (F := gradient Φ) (k := 3) (t := 0) hc
    ((H.regular.of_le (by simp)).contDiffAt)
  simp only [zero_smul,H.cubic] at h
  rw [← h,iteratedDeriv_smul_const (by fun_prop : ContDiffAt ℝ (3 : ℕ∞ω)
    (fun t : ℝ => t ^ 3) 0),iteratedDeriv_fun_pow_zero]
  norm_num [Nat.factorial]

lemma bound {Φ₁ : E n → ℝ} (H : Fourth Φ) (J : Fourth Φ₁) (ha : 0 ≤ a)
    (he : ∀ x, ‖x‖ ≤ 1 → |Φ x - Φ₁ x| ≤ a) (hx : ‖x‖ ≤ 1) :
    ‖gradient Φ x - gradient Φ₁ x‖ ≤ 16384*a := by
  have D : Fourth (Φ-Φ₁) := ⟨H.smooth.sub J.smooth,fun t x => by
    rw [Pi.sub_apply,H.scale,J.scale,Pi.sub_apply,sub_mul]⟩
  have h : ‖iteratedFDeriv ℝ 3 (gradient (Φ - Φ₁)) 0‖ ≤ 4096 * (a * (4:ℕ).factorial) :=
    RadialJet.estimate H.smooth.contDiffAt J.smooth.contDiffAt le_rfl ha fun y hy => by
      simpa only [H.along,J.along,if_true] using he y hy
  have hd := (iteratedFDeriv ℝ 3 (gradient (Φ - Φ₁)) 0).le_opNorm (fun _ => x)
  rw [third D,norm_smul,Real.norm_eq_abs,RadialJet.gradient_sub H.smooth.contDiffAt
    J.smooth.contDiffAt] at hd
  have hl := hd.trans (mul_le_of_le_one_right (norm_nonneg _)
    (by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hx))
  norm_num [Nat.factorial] at h hl
  linarith

end Corner.FibreGradient
