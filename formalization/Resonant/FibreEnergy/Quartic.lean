module
public import Resonant.FibreEnergy.Projected

@[expose] public noncomputable section
namespace Corner.FibreEnergy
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
set_option linter.concreteInstances false
variable [warp : FibreGauge.Warp]
variable {s : ℝ}
variable {E₀ : Fin n → Packet l} {y₀ : Packet l}
open BandRank (left right)


namespace Bridge
variable (H : Bridge R v M S K e G U β c₀ J A)
include H

lemma inverse (hg : StaticRoot.AxialGood R v M (left R K) (right R K) n d) (hx : ∀ᶠ i in R.l, ‖ξ i‖ ≤ 1)
    (hu : Tame R M r₀) (hv : Tame R M r₁)
    (he : ∀ᶠ i in R.l, AxialModelInverseSquare v M (R.h i) (e i) (ξ i) (r₁ i) ∧
      PacketGap.Residual v M (R.h i) 0 (r₁ i) (Packets.project (e i) (r₀ i)))
    (hs : Approx R (fun i => source β (lifted J e i (ξ i))) (fun i => J i (r₀ i))) :
    Approx R (fun i => solve G (A i) (source β (lifted J e i (ξ i)))) (fun i => J i (r₁ i)) := by
  have hw := H.remove hu hs (H.small hg hx)
  have hq := Tame.project H.basis.tame hu S
  obtain ⟨p,hp,ha⟩ := H.model.action hv hq (Cost.zero R true) (he.mono fun _ h => h.2)
  have h' := hw.trans (Approx.symm ⟨H.model.bounded hq,hp⟩)
  have hf := H.physical.fixed.mono fun i h => source_fixed H.physical.weight (h (ξ i))
  exact compare H.physical H.decides (H.model.fixed hv) (H.model.bounded hv) hf
    h'.diff (H.orthogonal hv (he.mono fun _ h => h.1.2.1)) ha

lemma quartic (hg : StaticRoot.AxialGood R v M (left R K) (right R K) n d) (hx : ∀ᶠ i in R.l, ‖ξ i‖ ≤ 1) :
    ∃ r₁ : ι → Packet l,
      (∀ᶠ i in R.l, AxialModelInverseSquare v M (R.h i) (e i) (ξ i) (r₁ i)) ∧
      Approx R (fun i => fourth G (A i) β (read R c₀ i) (lifted J e i (ξ i)))
        (fun i => coeffs v M (R.h i) (e i) (ξ i) (r₁ i) 4) := by
  have hc := ball_cost hx
  obtain ⟨hF,Y,hY,he⟩ := H.control.axial_inverse H.basis.frame (gap R v M K)
    H.basis.tame (axis_cost hc)
  have hs := H.squared hc
  have hp := H.paired hF hY hs (H.inverse hg hx hF hY he hs)
  refine ⟨Y,he.mono fun _ h => h.1,(hp.smul (-1/2)).congr ?_ ?_⟩
  · exact Eventually.of_forall fun i => by simp only [fourth,read,smul_eq_mul]; ring
  · exact Eventually.of_forall fun i => by simp only [coeffs,smul_eq_mul]; ring

end Bridge

end Corner.FibreEnergy
