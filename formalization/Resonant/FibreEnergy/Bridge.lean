module
public import Resonant.FibreEnergy.Stability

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


def source (β : Weight B) (p : X B) := β.square * p^2

lemma source_fixed (hw : β.vec ∈ G.fixed) (hp : p ∈ G.fixed) :
    source β p ∈ G.fixed := by
  rw [source,sq]
  exact G.mul (G.sq hw) (G.mul hp hp)

lemma source_cost (β : Weight B) (hp : Cost R false P) :
    Cost R false (fun i => source β (P i)) := by
  simp only [source,sq]
  exact (hp.mul hp).mul_left (Cost.const R β.square)

def cube (β : Weight B) (c : ℝ) (p : X B) := c * β.mass (source β p) p

def fourth (G : Symmetries B) (D : Solver G) (β : Weight B) (c : ℝ) (p : X B) :=
  -(c * β.mass (source β p) (solve G D (source β p))) / 2

abbrev read (R : Regime ι) (c : Line) (i : ι) := c (R.h i)

lemma axis_cost (hx : Cost R false ξ) (a : Fin n) : Cost R false (fun i => ξ i a) :=
  hx.clm (EuclideanSpace.proj a)

lemma ball_cost (hx : ∀ᶠ i in R.l, ‖ξ i‖ ≤ 1) : Cost R false ξ := Cost.of_le (Rate.const R zero_le_one) hx

set_option linter.concreteInstances false
variable [warp : FibreGauge.Warp]
variable {s : ℝ}

structure Bridge (R : Regime ι) (v : Normal) (M : Fin l → Cylinder) (S : Meridian.Scale)
    (K : ℝ) (e : ι → Fin n → Packet l) (G : Symmetries B)
    (U : Family N) (β : Weight B) (c : Line) (J : ι → Packet l → X B)
    (A : ι → Solver G) : Prop where
  decides : Decides R
  control : PacketBounds.Control v M S
  basis : FibreFrame.Modes R v M K e
  model : FibreTrial.Transfer R v M G U β c J
  physical : FibreInverse.Green R G β U (read R c) (lifted J e) A

namespace Bridge
variable (H : Bridge R v M S K e G U β c₀ J A)
include H

lemma combined (hx : Cost R false ξ) :
    Approx R (fun i => lifted J e i (ξ i)) (fun i => J i (packetSum (e i) (ξ i))) := by
  refine (Approx.refl (H.model.bounded (Tame.combine H.basis.tame (axis_cost hx)))).congr ?_ .rfl
  filter_upwards [H.model.combine H.basis.tame] with i hi
  rw [lifted,span_apply,hi]

lemma squared (hx : Cost R false ξ) :
    Approx R (fun i => source β (lifted J e i (ξ i)))
      (fun i => J i (PacketBounds.axial_source M (R.h i) (e i) (ξ i))) := by
  have hu := Tame.combine H.basis.tame (axis_cost hx)
  have hh := (Approx.refl (Cost.const R β.square)).mul (H.combined hx).square
  exact hh.trans (Approx.symm ⟨hh.right,H.model.square hu⟩)

lemma paired (hu : Tame R M r₀) (hv : Tame R M r₁)
    (hp : Approx R P (fun i => J i (r₀ i))) (hq : Approx R Q (fun i => J i (r₁ i))) :
    Approx R (fun i => c₀ (R.h i) * β.mass (P i) (Q i)) (fun i => packetPair (r₀ i) (r₁ i)) :=
  (mass_close β H.physical.scale hp hq).trans ⟨hu.pair hv S,H.model.mass hu hv⟩

lemma cubic (hx : Cost R false ξ) :
    Approx R (fun i => cube β (c₀ (R.h i)) (lifted J e i (ξ i)))
      (fun i => packetPair (PacketBounds.axial_source M (R.h i) (e i) (ξ i))
        (packetSum (e i) (ξ i))) := by
  have hu := Tame.combine H.basis.tame (axis_cost hx)
  exact H.paired (H.control.axial_square hu) hu (H.squared hx) (H.combined hx)

end Bridge

end Corner.FibreEnergy
