module
public import Resonant.FibreSolve.Defect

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


abbrev response (G : Symmetries B) (β : Weight B) (A : ι → Solver G)
    (F : ι → Frame B n) (ξ : ι → E n) (i : ι) :=
  solve G (A i) (FibreEnergy.source β (F i (ξ i)))

namespace Values
variable (H : FibreScale.Chosen R G β U σ F A d r Z₀ p₀) (C : Values R G β U σ F r p₀ ξ W)
include H C

theorem response_close : Approx R (delta F r ξ W) (response G β A F ξ) := by
  have hv := (close H C).square
  have hh := (Approx.refl (Cost.const R β.square)).mul hv
  have hp := hh.add (Approx.zero (correction_flat H (ball_cost C.unit)))
  have hq : ∀ᶠ i in R.l, FibreEnergy.source β (F i (ξ i)) ∈ G.fixed :=
    H.fixed.mono fun _ h => source_fixed H.weight (h _)
  have ht : ∀ᶠ i in R.l, delta F r ξ W i - response G β A F ξ i ∈ G.fixed :=
    (delta_mem H C).mono fun _ h => G.fixed.sub_mem h (solve_mem G _ _)
  refine ⟨solve_cost H.cost hh.right, FibreEnergy.flat H.toBounds H.decides ht hp.diff ?_⟩
  filter_upwards [H.inverse,delta_eq H C,hq] with i hi he hq'
  simp only [add_zero]
  exact penal_sub he (FibreEnergy.solves hi hq')

lemma paired : Approx R
    (fun i => dual β (σ i) (F i) (mixed β (F i (ξ i) + W i) (delta F r ξ W i)))
    (fun i => (2:ℝ) • dual β (σ i) (F i)
      (mixed β (F i (ξ i)) (response G β A F ξ i))) := by
  have ht := close H C
  have hs := (Approx.refl ht.right).add ht
  have hm := (Approx.refl (Cost.const R β.square)).mul (hs.mul (response_close H C))
  refine (hm.op (dual_cost β H.scale H.bounded)).congr .rfl ?_
  exact Eventually.of_forall fun i => by
    simp only [mixed,add_mul,mul_add,map_add,two_smul]
end Values

end Corner.FibreSolve
