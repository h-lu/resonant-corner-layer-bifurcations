module
public import Resonant.FibreInverse.Test

@[expose] public noncomputable section
namespace Corner.FibreInverse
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


lemma divide {Y : Type} [NormedAddCommGroup Y] {f g : ι → Y}
    (hg : Cost R δ g) (hs : ∀ᶠ i in R.l, R.h i ^ K * ‖f i‖ ≤ ‖g i‖) :
    Cost R δ f := by
  apply Cost.of_le (Rate.prod (Rate.power R (-K)) hg (Eventually.of_forall fun _ => norm_nonneg _))
  filter_upwards [R.pos,hs] with i hi he
  rw [Real.rpow_neg hi.le,le_inv_mul_iff₀ (Real.rpow_pos_of_pos hi K)]
  exact he

lemma gain (H : Prepared G U R) (hp : Cost R true P)
    (he : ∀ᶠ i in R.l, Acts (R.h i) (ref B U (R.h i)) (W i) (β.density * P i))
    (hs : ∀ᶠ i in R.l, R.h i ^ K * ‖embed β (W i)‖ ≤ ‖embed β (P i)‖) :
    Cost R true W := by
  have hv := divide (hp.clm (embed β)) hs
  have hg := (hp.mul_left (Cost.const R β.density)).smul (invPow R 2)
  refine Forced.gain (H.potential 0).value hg (Cluster.ordinary_cost β hv) ?_
  filter_upwards [R.pos,he] with i hi hh
  rw [Isolate.acts_iff hi,smul_inv_smul₀ (pow_ne_zero 2 hi.ne')]
  exact hh

lemma mix (hh : ∀ x, Acts h u (T x) (β.density * Z x))
    (he : Acts h u w (β.density * p)) (x : E n) (t : ℝ) :
    Acts h u (T x + t • w) (β.density * (Z x + t • p)) := by
  rw [mul_add,mul_smul_comm]
  exact (hh x).add (he.smul t)

lemma recover (β : Weight B) (c : ℝ) (T : Frame B n) (x : E n) (t : ℝ) (w : X B) :
    x = dual β c T (T x + t • w) - t • dual β c T w -
      ((dual β c T).comp T - ContinuousLinearMap.id ℝ (E n)) x := by
  rw [map_add,map_smul,add_sub_cancel_right,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,sub_sub_cancel]

lemma Bounds.recover (H : Bounds R G β U σ F) (hx : Cost R false ξ) (ht : Cost R false α)
    (hw : Cost R true (fun i => dual β (σ i) (F i) (W i)))
    (hp : Cost R true (fun i => F i (ξ i) + α i • W i)) :
    Cost R true ξ ∧ Cost R true (fun i => α i • W i) := by
  have hd := dual_cost β H.scale H.bounded
  have ha : Cost R true ξ :=
    (((apply_right hd hp).sub (hw.smul ht)).sub (apply_left H.gram hx)).congr
      (Eventually.of_forall fun _ => FibreInverse.recover ..)
  exact ⟨ha,(hp.sub (apply_right H.bounded ha)).congr
    (Eventually.of_forall fun _ => (add_sub_cancel_left ..).symm)⟩

end Corner.FibreInverse
