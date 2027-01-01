module
public import Resonant.FibreEnergy.Response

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


def opSize (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : FibreInverse.Endo Y) := ‖D‖

abbrev size (G : Symmetries B) (D : Solver G) := opSize (↥G.fixed) D

lemma op_nn {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : FibreInverse.Endo Y) :
    0 ≤ opSize Y D := norm_nonneg _

lemma op_cost {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : ι → FibreInverse.Endo Y} (h : EndCost R Y D) :
    Cost R false (fun i => opSize Y (D i)) := norm_cost h

lemma op_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : FibreInverse.Endo Y) (p : Y) : ‖D p‖ ≤ opSize Y D * ‖p‖ := D.le_opNorm p

lemma size_nn (G : Symmetries B) (D : Solver G) : 0 ≤ size G D := op_nn (Y := ↥G.fixed) D

lemma size_cost (hA : EndCost R ↥G.fixed A) :
    Cost R false (fun i => size G (A i)) := op_cost (Y := ↥G.fixed) hA

lemma norm_solve (G : Symmetries B) (D : Solver G) (p : X B) :
    ‖solve G D p‖ ≤ size G D * ‖p‖ := by
  by_cases hp : p ∈ G.fixed
  · rw [solve_eq D hp]
    exact op_le (Y := ↥G.fixed) D (⟨p,hp⟩ : G.fixed)
  rw [solve,dif_neg hp,norm_zero]
  exact mul_nonneg (size_nn ..) (norm_nonneg _)

lemma solve_cost (hA : EndCost R ↥G.fixed A) (hp : Cost R δ P) :
    Cost R δ (fun i => solve G (A i) (P i)) :=
  Cost.of_le (Rate.prod (A := fun i => size G (A i)) hA hp (Eventually.of_forall fun _ => norm_nonneg _))
    (Eventually.of_forall fun _ => norm_solve ..)

lemma solve_close (hA : EndCost R ↥G.fixed A) (hc : Approx R P Q)
    (hp : ∀ᶠ i in R.l, P i ∈ G.fixed) (hq : ∀ᶠ i in R.l, Q i ∈ G.fixed) :
    Approx R (fun i => solve G (A i) (P i)) (fun i => solve G (A i) (Q i)) :=
  ⟨solve_cost hA hc.right,(solve_cost hA hc.diff).congr
    ((hp.and hq).mono fun _ h => (solve_sub _ h.1 h.2).symm)⟩

lemma norm_clm (β : Weight B) (hc : Cost R false σ) (hp : Cost R false P)
    (hq : Cost R δ Q) : Cost R δ (fun i => σ i * β.mass (P i) (Q i)) :=
  by
    have hb := hp.clm (Z := X B →L[ℝ] ℝ) β.mass
    have hz := apply_right hb hq
    exact hz.mul_left hc

lemma mass_close (β : Weight B) (hc : Cost R false σ) (hp : Approx R P Q) (hw : Approx R W H₀) :
    Approx R (fun i => σ i * β.mass (P i) (W i)) (fun i => σ i * β.mass (Q i) (H₀ i)) := by
  refine ⟨norm_clm β hc hp.right hw.right,?_⟩
  apply ((norm_clm β hc hp.left hw.diff).add (norm_clm β hc hw.right hp.diff)).congr
  exact Eventually.of_forall fun i => by
    simp only [map_sub,β.comm (H₀ i),ContinuousLinearMap.sub_apply]
    ring

end Corner.FibreEnergy
