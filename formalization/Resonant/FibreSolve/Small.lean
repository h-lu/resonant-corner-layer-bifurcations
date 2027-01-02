module
public import Resonant.FibreSolve.Reduction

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


theorem Values.error (H : FibreScale.Chosen R G β U σ F A d r Z₀ p₀)
    (C : Values R G β U σ F r p₀ ξ W) :
    Cost R true (fun i => reduced β (σ i) (r i) (F i) (ξ i) (W i) -
      gradient3 G (A i) β (σ i) (F i) (ξ i)) := by
  have ht := dual_cost β H.scale H.bounded
  have h₁ := H.dividedC C.unit
  have h₂ := (C.paired H).diff
  have h₃ := apply_right ht H.rhs
  have h₄ := apply_left (dual_cost β H.scale H.dividedZ) C.bounded
  have h₅ := apply_left H.dividedG ((apply_right ht C.bounded).sub (ball_cost C.unit))
  apply ((((h₁.sub h₂).add h₃).add h₄).add h₅).congr
  filter_upwards [R.pos,H.pos,H.equation,C.equation] with i hh hs he hw
  rw [identity hh hs he hw,gradient3,neg_smul]
  unfold delta response
  abel

def reducedMap (β : Weight B) (c s : ℝ) (T : Frame B n) (V : E n → X B) :=
  fun x => reduced β c s T x (V x)

lemma continuous (β : Weight B) (c s : ℝ) (T : Frame B n)
    (hc : ContinuousOn V (BallZero.disk n)) :
    ContinuousOn (reducedMap β c s T V) (BallZero.disk n) :=
  (continuousOn_const (c := s⁻¹)).smul ((continuousOn_const (c := s⁻¹)).smul
    (continuousOn_id.sub ((dual β c T).continuous.comp_continuousOn hc)))

theorem zeros (H : FibreScale.Chosen R G β U σ F A d r Z₀ p₀) (C : Branch R G β A F r p₀ Y) :
    ∀ᶠ i in R.l, ∃ x, ‖x‖ ≤ 1 ∧ x = dual β (σ i) (F i) (Y i x) := by
  have he := FibreGradient.root H.toGreen H.decides H.quartic
    (fun i => reducedMap β (σ i) (r i) (F i) (Y i))
    (C.cont.mono fun _ hi => continuous _ _ _ _ hi) (fun _ h => (C.values H h).error H)
  filter_upwards [he,H.pos] with i ⟨x,hx,hi⟩ hr
  have hs := inv_ne_zero hr.ne'
  simp only [reducedMap,reduced,smul_eq_zero,hs,false_or,sub_eq_zero] at hi
  exact ⟨x,hx,hi⟩

end Corner.FibreSolve
