module
public import Resonant.FibreInverse.Rank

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


lemma balance (β : Weight B) (c : ℝ) (hh : 0 < h)
    (hf : ∀ x, Acts h u (T x) (β.density * Z x)) (hw : Acts h u w (β.density * q)) :
    dual β c T q = dual β c Z w := by
  ext i
  rw [dual_apply,dual_apply,β.comm,β.mass_left,β.mass_left]
  exact congrArg (c * ·) ((hf (axis i)).symm hw hh |>.trans (Folds.pair_comm _ _)).symm

lemma tested (hh : 0 < h) (hf : ∀ x, Acts h u (T x) (β.density * Z x))
    (hw : Penal β h c u T w p) :
    dual β c T w = dual β c T p - dual β c Z w -
      ((dual β c T).comp T - ContinuousLinearMap.id ℝ (E n)) (dual β c T w) := by
  have he := balance β c hh hf hw
  rw [map_sub] at he
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,← he]
  abel

lemma Bounds.coords (H : Bounds R G β U σ F) (hw : Cost R false W) (hp : Cost R true P)
    (he : ∀ᶠ i in R.l, Penal β (R.h i) (σ i) (ref B U (R.h i)) (F i) (W i) (P i)) :
    Cost R true (fun i => dual β (σ i) (F i) (W i)) := by
  obtain ⟨Z,hz,ha⟩ := H.residual
  have hd := dual_cost β H.scale H.bounded
  have hd' := dual_cost β H.scale hz
  apply (((apply_right hd hp).sub (apply_left hd' hw)).sub
    (apply_left H.gram (apply_right hd hw))).congr
  filter_upwards [R.pos,ha,he] with i hi ht hq
  exact tested hi ht hq

lemma Bounds.remove (H : Bounds R G β U σ F) (hw : Cost R false W) (hp : Cost R true P)
    (he : ∀ᶠ i in R.l, Penal β (R.h i) (σ i) (ref B U (R.h i)) (F i) (W i) (P i)) :
    ∃ Q : ι → X B, Cost R true Q ∧
      ∀ᶠ i in R.l, Acts (R.h i) (ref B U (R.h i)) (W i) (β.density * Q i) :=
  ⟨_,hp.sub (apply_right H.bounded (H.coords hw hp he)),he⟩

end Corner.FibreInverse
