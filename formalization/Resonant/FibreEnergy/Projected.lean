module
public import Resonant.FibreEnergy.Polar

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

lemma coords (hu : Tame R M r₀) (hp : Approx R P (fun i => J i (r₀ i))) :
    Approx R (fun i => dual β (read R c₀ i) (lifted J e i) (P i))
      (fun i => Packets.coords (e i) (r₀ i)) := by
  refine ⟨vector_cost (Tame.coords H.basis.tame hu S),vector_cost fun a => ?_⟩
  have he := H.basis.tame a
  apply (H.paired he hu (Approx.refl (H.model.bounded he)) hp).diff.congr
  exact Eventually.of_forall fun i => by
    change dual β _ (lifted J e i) (P i) a - Packets.coords (e i) (r₀ i) a = _
    rw [dual_apply,column]
    rfl

lemma orthogonal (hu : Tame R M r₀) (ho : ∀ᶠ i in R.l, MPerp (e i) (r₀ i)) :
    Cost R true (fun i => dual β (read R c₀ i) (lifted J e i) (J i (r₀ i))) := by
  apply Approx.flat
  refine (H.coords hu (Approx.refl (H.model.bounded hu))).congr .rfl ?_
  filter_upwards [ho] with i hi
  ext a
  exact (hi a).symm

lemma remove (hu : Tame R M r₀) (hp : Approx R P (fun i => J i (r₀ i)))
    (ht : Cost R true (fun i => dual β (read R c₀ i) (lifted J e i) (P i))) :
    Approx R P (fun i => J i (Packets.project (e i) (r₀ i))) := by
  let x := fun i => Packets.coords (e i) (r₀ i)
  have hx : Cost R true x := ((H.coords hu hp).symm.trans (Approx.zero ht)).flat
  have hq := Tame.combine (X := x) H.basis.tame (Tame.coords H.basis.tame hu S)
  have hy := H.combined hx.bounded
  have hz := (Approx.zero (apply_right H.physical.bounded hx)).symm.trans hy
  refine (hp.sub hz).congr (Eventually.of_forall fun _ => (sub_zero _).symm) ?_
  filter_upwards [H.model.sub hu hq] with i hi
  exact hi

lemma small (hg : StaticRoot.AxialGood R v M (left R K) (right R K) n d)
    (hx : ∀ᶠ i in R.l, ‖ξ i‖ ≤ 1) :
    Cost R true (fun i => gradient2 β (read R c₀ i) (lifted J e i) (ξ i)) :=
  projection β (read R c₀) (lifted J e) (fun _ h => H.cubic_small hg h) hx

end Bridge

end Corner.FibreEnergy
