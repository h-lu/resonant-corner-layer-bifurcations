module
public import Resonant.PoleInverse.Absorb

@[expose] public noncomputable section
namespace Corner.PoleInverse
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

def energyLimit (v : Normal) (s : ℝ) (κ : Bool) := if κ then 4*(v.a*(1-s)) else 0

def vector (S : Scale) (G : Block v P) (κ τ : Bool) (x h : ℝ) (n m : ℕ) :=
  state S v (G.Y x) h (degree κ m) (force G τ x h n m)

def amount (G : Block v P) (κ τ : Bool) (x h : ℝ) (n m : ℕ) :=
  moment v (G.Y x) h (degree κ m) (force G τ x h n m)

lemma gap_of (he : Quartic.Allowed v M h m) (κ : Bool) :
    Gap v M h (degree κ m) := by
  cases κ
  · exact he.zero
  exact he.twice

include H₀
lemma degree_limit (κ : Bool) :
    Tendsto (fun i => (R.h i*degree κ (D i))^2) R.l (𝓝 (energyLimit v s κ)) := by
  cases κ
  · simp [degree,energyLimit]
    exact tendsto_const_nhds
  have he := H₀.track.second.const_mul 4
  refine he.congr' ?_
  filter_upwards with i
  simp only [degree,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat]
  ring

include hs
lemma variation (κ : Bool) :
    ∃ B > 0, ∀ᶠ i in R.l, Difference (G.Y x) (R.h i)
      (changeOp S G x (Y i) (R.h i) (T i) (degree κ (D i))) (Y i-x) B :=
  PoleForm.difference H₀ hs (degree_limit H₀ κ)

lemma equations (κ τ : Bool) :
    ∀ᶠ i in R.l,
      Solution v (G.Y x) (R.h i) (degree κ (D i)) (force G τ x (R.h i) (N i) (D i))
        (vector S G κ τ x (R.h i) (N i) (D i)) ∧
      Solution v (G.Y (Y i)) (T i) (degree κ (D i)) (force G τ (Y i) (T i) (N i) (D i))
        (vector S G κ τ (Y i) (T i) (N i) (D i)) := by
  obtain ⟨_,_,ha⟩ := PoleSource.sources H₀
  filter_upwards [ha,PoleSource.allowed H₀] with i he hi
  exact ⟨solution hs G.cal hi.1.valid (gap_of hi.1 κ) (he τ).left,
    solution hs G.cal hi.2.valid (gap_of hi.2 κ) (he τ).right⟩

theorem close (κ τ : Bool) (hε : 0 < ε) :
    ∀ᶠ i in R.l,
      let u := vector S G κ τ x (R.h i) (N i) (D i)
      let w := vector S G κ τ (Y i) (T i) (N i) (D i)
      normE (G.Y x) (R.h i) (w-u) ≤ ε * (1 + normE (G.Y x) (R.h i) u) := by
  obtain ⟨A,hA,ha⟩ := PoleSource.sources H₀
  obtain ⟨B,hB,hb⟩ := variation H₀ hs κ
  filter_upwards [ha,hb,PoleSource.allowed H₀,equations H₀ hs κ τ,H₀.wide,
    PoleForm.coercive H₀ hs,R.scale,small H₀ S hA hB hε] with i he hf hi hu hw hc hh ht
  exact compare hs G.cal hi.1.valid (gap_of hi.1 κ) (hw κ) hc hh.2 hu.1 hu.2
    (he τ) hA hB hf hε ht

end Corner.PoleInverse
