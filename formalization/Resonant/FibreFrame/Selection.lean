module
public import Resonant.FibreFrame.Linear
public import Resonant.FibreModel.Roots
public import Resonant.FrameMatch.Transport

@[expose] public noncomputable section
namespace Corner.FibreFrame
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


abbrev band (R : Regime ι) (K : ℝ) :=
  BandTransfer.levels (BandRank.left R K) (BandRank.right R K)

structure Modes (R : Regime ι) (v : Normal) (M : Fin l → Cylinder) (K : ℝ)
    (e : ι → Fin n → Packet l) : Prop where
  frame : ∀ᶠ i in R.l, MFrame v M (R.h i) (band R K i) (e i)
  tame : ∀ j, Tame R M (fun i => e i j)
  eigen : ∀ j, ∃ b : ι → ℝ, Cost R true b ∧
    ∀ᶠ i in R.l, MMode v M (R.h i) (b i) (e i j)

lemma gap (R : Regime ι) (v : Normal) (M : Fin l → Cylinder) (K : ℝ) :
    ∀ᶠ i in R.l, PacketBounds.Gap v M (R.h i) K (band R K i) :=
  Eventually.of_forall fun _ _ _ _ h => abs_le.mp h

lemma select (hc : PacketBounds.Control v M S) (hK : BandRank.Minimum R v M K n) :
    ∃ e : ι → Fin n → Packet l, Modes R v M (K+1) e := by
  have hw := hK.valid (S := 1) one_pos
  have hh : ∀ᶠ i in R.l, ∃ (a : Fin n → ℝ) (e : Fin n → Packet l),
      FrameMatch.Basis v M (R.h i) (band R (K+1) i) a e := by
    filter_upwards [hw,hc.systems R] with i hi ⟨P⟩
    obtain ⟨e,he,a,ha⟩ := PacketFrame.basis P hi.2.2.2.1
    exact ⟨a,e,he,ha⟩
  obtain ⟨a,e,he⟩ := ReverseTransfer.select₂ hh
  have hm (j : Fin n) := he.mono fun _ h => (h.modes j).2
  refine ⟨e,he.mono fun _ h => h.frame,fun j => hc.mode (hm j) zero_le_one ?_,fun j =>
    ⟨fun i => a i j,?_,hm j⟩⟩
  · filter_upwards [hw,he] with i hi hj
    exact (abs_lt.mpr ⟨hi.1.trans_le (hj.modes j).1.1,(hj.modes j).1.2.trans_lt hi.2.1⟩).le
  · intro L
    filter_upwards [he,(hK.deeper (le_of_lt (lt_add_one K))).flat L] with i hi hj
    rw [Real.norm_eq_abs]
    exact hj _ _ (hi.modes j).2 (abs_le.mpr (hi.modes j).1)

end Corner.FibreFrame
