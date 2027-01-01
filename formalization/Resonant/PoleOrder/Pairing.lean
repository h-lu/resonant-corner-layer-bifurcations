module
public import Resonant.PoleOrder.Identity

@[expose] public noncomputable section
namespace Corner.PoleOrder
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

def size (S : Scale) (G : Block v P) (κ τ : Bool) (x : ℝ) (R : Regime ι) (N D : ι → ℕ) :=
  fun i => normE (G.Y x) (R.h i) (vector S G κ τ x (R.h i) (N i) (D i))

def slopes (G : Block v P) (κ τ : Bool) (x : ℝ) (R : Regime ι) (N D : ι → ℕ)
    (Y T : ι → ℝ) := fun i => sec G κ τ x (Y i) (R.h i) (T i) (N i) (D i)

def principal (M : Cylinder) (h x s μ : ℝ) (u : graph S.A) :=
  main M h (2*(1-s)/x) (-2*s/x*μ) u

lemma size_nn (S : Scale) (G : Block v P) (κ τ : Bool) (x : ℝ) (R : Regime ι) (N D : ι → ℕ)
    (i : ι) : 0 ≤ size S G κ τ x R N D i := ModeCut.nn ..

include H₀ hs
lemma change_source (κ τ : Bool) : Lower R (size S G κ τ x R N D) (fun i =>
    errSource S (force G τ x (R.h i) (N i) (D i)) (force G τ (Y i) (T i) (N i) (D i))
      (vector S G κ τ x (R.h i) (N i) (D i)) (vector S G κ τ (Y i) (T i) (N i) (D i))
      (Y i-x)) := by
  obtain ⟨A,hA,ha⟩ := PoleSource.sources H₀
  apply first_order (C := Real.sqrt period*A)
  filter_upwards [apart H₀,ha,PoleInverse.close H₀ hs κ τ one_pos] with i hi he hc
  exact source_estimate hi (he τ) hA hc

lemma change_vector (κ τ : Bool) : Lower R (size S G κ τ x R N D) (fun i =>
    errForm (changeOp S G x (Y i) (R.h i) (T i) (degree κ (D i)))
      (vector S G κ τ x (R.h i) (N i) (D i)) (vector S G κ τ (Y i) (T i) (N i) (D i))
      (Y i-x)) := by
  obtain ⟨B,hB,hb⟩ := PoleInverse.variation H₀ hs κ
  apply mixed hB
  intro ε hε
  filter_upwards [apart H₀,hb,PoleInverse.close H₀ hs κ τ hε] with i hi he hc
  exact form_estimate hi he hB hc

lemma change_form (κ τ : Bool) : Lower R (size S G κ τ x R N D) (fun i =>
    let u := vector S G κ τ x (R.h i) (N i) (D i)
    energy (changeOp S G x (Y i) (R.h i) (T i) (degree κ (D i))) u / (Y i-x) -
      principal (G.Y x) (R.h i) x s (energyLimit v s κ) u) := by
  apply tiny
  intro ε hε
  filter_upwards [apart H₀,
    PoleForm.approximation H₀ hs (PoleInverse.degree_limit H₀ κ) hε] with i hi he
  dsimp only [size,principal]
  rw [div_sub' hi,abs_div,div_le_iff₀ (abs_pos.mpr hi),normE_sq,mul_right_comm ε]
  exact he _

theorem pairing (κ τ : Bool) : Lower R (size S G κ τ x R N D) (fun i =>
    slopes G κ τ x R N D Y T i +
      principal (G.Y x) (R.h i) x s (energyLimit v s κ)
        (vector S G κ τ x (R.h i) (N i) (D i))) := by
  refine (((change_source H₀ hs κ τ).sub (change_vector H₀ hs κ τ)).sub
    (change_form H₀ hs κ τ)).congr ?_
  filter_upwards [PoleSource.allowed H₀,PoleInverse.equations H₀ hs κ τ] with i hd he
  unfold changeOp
  rw [← identity hd.1.valid he.1 he.2]
  unfold slopes sec PoleInverse.amount
  ring

end Corner.PoleOrder
