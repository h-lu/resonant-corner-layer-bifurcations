module
public import Resonant.FibreShape.Order
public import Resonant.PoleTest.Channels
public import Resonant.PoleTest.Combination
public import Resonant.PoleTest.Exclude

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.PoleTest.Channels
namespace Corner.PoleTest
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g f₁ f₂ g₁ g₂ : Wave} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)
open ModeLocal (place Equation represented)
open ModeProduct (solve moment)
open PoleGap (Wide degree)
open PoleSource (axial_force Sources)
open Quartic (Gap)
open PoleForm (changeOp Coercive cost cost_pos Difference)
variable {Q : Op S} {M' : Cylinder} {u₁ u₂ : graph S.A}
variable {κ ν : Bool}
variable {V W U₀ U₁ U₂ : ι → ℝ} {E₀ : ι → ℝ} {Z : ι → graph S.A}
open PoleInverse (Solution vector amount energyLimit)
open PoleForm (main)
open PoleOrder (Bounded axial_slopes leading)
open SlowSup (Controlled Estimates)
open ModeGap (Setting Track ScaleLimit)
open ModeLocal (Gaps Inverse)
open ModeSource (spin spin_rapid)
variable {U₀' W' : ι → Wave} {Z₀ : ι → ℤ}
variable (H₁ : Setting v S (G.Y x) (G.levels x) (ShapeFrame.axial_waves G x))
include H₀

lemma axial_limiting (κ τ : Bool) :
    ScaleLimit R v (G.Y x) (fun i => degree κ (D i)) (ModeProduct.carrier τ N)
      (frequency s κ τ) := by
  cases κ <;> cases τ
  · exact ModeGap.zero_limit R v (G.Y x)
  · exact H₀.track.first_limit
  · exact H₀.track.second_limit
  exact H₀.track.both_limit

lemma axial_gaps (κ : Bool) : Gaps R v (G.Y x) (fun i => degree κ (D i)) := by
  cases κ
  · exact H₀.track.gap₀
  exact H₀.track.gap₂
include H₁

lemma axial_equations (κ τ : Bool) : Inverse R v (G.Y x) (fun i => degree κ (D i))
    (fun i => axial_force G τ x (R.h i) (N i) (D i)) (PoleOrder.axial_inverse G κ τ x R N D) :=
  ModeProduct.solved_along H₁.toEstimates (axial_gaps H₀ κ)
    (ModeProduct.axial_model H₁ H₀.along τ).center.control.rapid

lemma axial_away (κ τ : Bool) (hn : frequency s κ τ ≠ 1) :
    PoleOrder.Bounded R (axial_slopes G κ τ x R N D Y T) := by
  obtain ⟨_,hg⟩ := H₁.ground
  have hf (i : ι) : |(ModeProduct.carrier τ N i : ℝ)| ≤ 2*N i := by
    cases τ
    · simp [ModeProduct.carrier]
    exact ModeGap.twice_size N i
  obtain ⟨_,_,ho⟩ := (axial_limiting H₀ κ τ).disk H₁.toEstimates H₀.track.bound
    (Eventually.of_forall hf) hn
  exact PoleOrder.axial_bounded H₀ hg.potential κ τ
    (ho.control H₁.toEstimates H₀.track.large (axial_gaps H₀ κ)
      (ModeProduct.axial_model H₁ H₀.along τ).center (axial_equations H₀ H₁ κ τ))

lemma axial_resonant [R.l.NeBot] (κ τ : Bool) (hp : frequency s κ τ = 1)
    (hn : PoleOrder.leading v x s (energyLimit v s κ) ≠ 0) :
    ¬PoleOrder.Bounded R (axial_slopes G κ τ x R N D Y T) := by
  intro hb
  obtain ⟨_,hg⟩ := H₁.ground
  have hl := axial_limiting H₀ κ τ
  rw [hp] at hl
  exact axial_incompatible H₁.toEstimates hl (ModeProduct.axial_model H₁ H₀.along τ)
    (axial_equations H₀ H₁ κ τ) (PoleOrder.axial_converse H₀ hg.potential κ τ hn hb)
end Corner.PoleTest

-- Fibre-weighted version of Resonant.PoleTest.Combination
namespace Corner.PoleTest
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g f₁ f₂ g₁ g₂ : Wave} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)
open ModeLocal (place Equation represented)
open ModeProduct (solve moment)
open PoleGap (Wide degree)
open PoleSource (axial_force Sources)
open Quartic (Gap)
open PoleForm (changeOp Coercive cost cost_pos Difference)
variable {Q : Op S} {M' : Cylinder} {u₁ u₂ : graph S.A}
variable {κ ν : Bool}
variable {V W U₀ U₁ U₂ : ι → ℝ} {E₀ : ι → ℝ} {Z : ι → graph S.A}
open PoleInverse (Solution vector axial_amount energyLimit)
open PoleForm (main)
open PoleOrder (axial_slopes)
open PoleOrder renaming Bounded → Limited
open SlowSup (Controlled Estimates)
open ModeGap (Setting Track ScaleLimit)
open ModeLocal (Gaps Inverse)
open ModeSource (spin spin_rapid)
variable {U₀' W' : ι → Wave} {Z₀ : ι → ℤ}
variable (H₁ : Setting v S (G.Y x) (G.levels x) (ShapeFrame.axial_waves G x))
open PoleCount (axial_number mix)
open ModeProduct (axial_coeffB axial_coeffC)

def axial_transfer (G : AxialBlock v P) (σ : Bool) (x : ℝ) (R : Regime ι) (N D : ι → ℕ)
    (Y T : ι → ℝ) :=
  quotient R x Y (fun i => axial_number G σ x (R.h i) (N i) (D i))
    (fun i => axial_number G σ (Y i) (T i) (N i) (D i))
include H₀ in

lemma axial_transferred : Limited R (axial_transfer G σ x R N D Y T) := by
  obtain ⟨A,hA,ha⟩ := H₀.dist
  have hp := Meridian.positive
  refine ⟨period*(2^8+1)*A,by positivity,?_⟩
  filter_upwards [ha,R.pos,axial_points H₀,axial_inside_height H₀,H₀.first,H₀.second,axial_apart H₀]
    with i hi hh he ht h₁ h₂ hd
  exact numeric hh he.2.1 (ht _ right_mem_uIcc).2 h₁ h₂ hi.1 hd

lemma axial_combination (G : AxialBlock v P) (σ : Bool) (x : ℝ) (R : Regime ι) (N D : ι → ℕ)
    (Y T : ι → ℝ) (i : ι) :
    axial_transfer G σ x R N D Y T i =
      mix σ (-4*axial_slopes G false false x R N D Y T i - 2*axial_slopes G true true x R N D Y T i)
        (-4*(axial_slopes G false false x R N D Y T i + axial_slopes G false true x R N D Y T i +
          axial_slopes G true false x R N D Y T i)) := by
  cases σ <;>
    simp only [axial_transfer,quotient,axial_number,mix,axial_coeffB,axial_coeffC,ModeProduct.axial_self,ModeProduct.axial_joint,
      axial_slopes,PoleOrder.axial_sec,PoleInverse.axial_amount,degree,axial_force,SlowSource.axial_rhs,Bool.false_eq_true,
      ↓reduceIte] <;> ring
end Corner.PoleTest

-- Fibre-weighted version of Resonant.PoleTest.Exclude
namespace Corner.PoleTest
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g f₁ f₂ g₁ g₂ : Wave} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)
open ModeLocal (place Equation represented)
open ModeProduct (solve moment)
open PoleGap (Wide degree)
open PoleSource (force Sources)
open Quartic (Gap)
open PoleForm (changeOp Coercive cost cost_pos Difference)
variable {Q : Op S} {M' : Cylinder} {u₁ u₂ : graph S.A}
variable {κ ν : Bool}
variable {V W U₀ U₁ U₂ : ι → ℝ} {E₀ : ι → ℝ} {Z : ι → graph S.A}
open PoleInverse (Solution vector amount energyLimit)
open PoleForm (main)
open PoleOrder (axial_slopes)
open PoleOrder renaming Bounded → Limited
open SlowSup (Controlled Estimates)
open ModeGap (Setting Track ScaleLimit)
open ModeLocal (Gaps Inverse)
open ModeSource (spin spin_rapid)
variable {U₀' W' : ι → Wave} {Z₀ : ι → ℤ}
variable (H₁ : Setting v S (G.Y x) (G.levels x) (ShapeFrame.axial_waves G x))
include H₀ H₁

lemma axial_joint : Limited R (fun i =>
    axial_slopes G false true x R N D Y T i + axial_slopes G true false x R N D Y T i) := by
  have hu := axial_away H₀ H₁ false false (by norm_num [frequency])
  have hv := axial_away H₀ H₁ true true (by norm_num [frequency])
  have hw := (hu.scale (-4)).sub (hv.scale 2)
  have hc := isolate (axial_transferred H₀) hw
    (Eventually.of_forall (axial_combination G σ x R N D Y T))
  exact ((hc.scale (-1/4)).sub hu).congr (Eventually.of_forall fun i => by ring)

theorem axial_contradiction [R.l.NeBot] : False := by
  have ht := axial_joint H₀ H₁
  have hx := axial_xpos H₀
  have ha := G.cal.a_pos
  rcases H₀.pole with he|he
  · have hb := axial_away H₀ H₁ true false (by norm_num [frequency,he])
    exact axial_resonant H₀ H₁ false true (by norm_num [frequency,he])
      (by rw [he]; exact first_factor ha hx)
      ((ht.sub hb).congr (Eventually.of_forall fun i => by ring))
  have hb := axial_away H₀ H₁ false true (by norm_num [frequency,he])
  exact axial_resonant H₀ H₁ true false (by norm_num [frequency,he])
    (by rw [he]; exact second_factor ha hx)
    ((ht.sub hb).congr (Eventually.of_forall fun i => by ring))
omit H₀ H₁

theorem axial_excluded (G : AxialBlock v P) (K : Set ℝ) : PoleCount.AxialExcluded G K := by
  intro x R _ N D s σ Y T h
  obtain ⟨S,he⟩ := PoleGap.axial_setting (axial_inside h h.mem) h.split
  exact axial_contradiction h he
end Corner.PoleTest
