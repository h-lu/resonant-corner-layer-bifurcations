module
public import Resonant.PoleTest.Combination

@[expose] public noncomputable section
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
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : Double G K x R N D s σ Y T)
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
open PoleOrder (slopes)
open PoleOrder renaming Bounded → Limited
open SlowSup (Controlled Estimates)
open ModeGap (Setting Track ScaleLimit)
open ModeLocal (Gaps Inverse)
open ModeSource (spin spin_rapid)
variable {U₀' W' : ι → Wave} {Z₀ : ι → ℤ}
variable (H₁ : Setting v S (G.Y x) (G.levels x) (ShapeFrame.waves G x))

lemma first_factor (ha : 0 < v.a) (hx : 0 < x) :
    PoleOrder.leading v x (1/4) (energyLimit v (1/4) false) ≠ 0 := by
  simp only [PoleOrder.leading,energyLimit,Bool.false_eq_true,↓reduceIte,mul_zero,sub_zero]
  exact (mul_pos (div_pos (by norm_num) hx) ha).ne'

lemma second_factor (ha : 0 < v.a) (hx : 0 < x) :
    PoleOrder.leading v x (3/4) (energyLimit v (3/4) true) ≠ 0 := by
  have he : PoleOrder.leading v x (3/4) (energyLimit v (3/4) true) = -(3/2/x*v.a) := by
    simp only [PoleOrder.leading,energyLimit,↓reduceIte]; ring
  rw [he]
  exact neg_ne_zero.mpr (mul_pos (div_pos (by norm_num) hx) ha).ne'

include H₀ H₁
lemma joint : Limited R (fun i =>
    slopes G false true x R N D Y T i + slopes G true false x R N D Y T i) := by
  have hu := away H₀ H₁ false false (by norm_num [frequency])
  have hv := away H₀ H₁ true true (by norm_num [frequency])
  have hw := (hu.scale (-4)).sub (hv.scale 2)
  have hc := isolate (transferred H₀) hw
    (Eventually.of_forall (combination G σ x R N D Y T))
  exact ((hc.scale (-1/4)).sub hu).congr (Eventually.of_forall fun i => by ring)

theorem contradiction [R.l.NeBot] : False := by
  have ht := joint H₀ H₁
  have hx := xpos H₀
  have ha := G.cal.a_pos
  rcases H₀.pole with he|he
  · have hb := away H₀ H₁ true false (by norm_num [frequency,he])
    exact resonant H₀ H₁ false true (by norm_num [frequency,he])
      (by rw [he]; exact first_factor ha hx)
      ((ht.sub hb).congr (Eventually.of_forall fun i => by ring))
  have hb := away H₀ H₁ false true (by norm_num [frequency,he])
  exact resonant H₀ H₁ true false (by norm_num [frequency,he])
    (by rw [he]; exact second_factor ha hx)
    ((ht.sub hb).congr (Eventually.of_forall fun i => by ring))

omit H₀ H₁
theorem excluded (G : Block v P) (K : Set ℝ) : PoleCount.Excluded G K := by
  intro x R _ N D s σ Y T h
  obtain ⟨S,he⟩ := PoleGap.setting (inside h h.mem) h.split
  exact contradiction h he

theorem analysis (hv : Calibrated v) (hf : TorusFamily P) : TorusAnalysis v P :=
  PoleCount.analysis hv hf fun G K _ _ => excluded G K

end Corner.PoleTest
