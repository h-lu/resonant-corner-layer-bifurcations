module
public import Resonant.PoleTest.Channels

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

open PoleCount (number mix)
open ModeProduct (coeffB coeffC)
def quotient (R : Regime ι) (x : ℝ) (Y : ι → ℝ) (U V : ι → ℝ) :=
  fun i => period * (V i - U i) / (Y i-x)

def transfer (G : Block v P) (σ : Bool) (x : ℝ) (R : Regime ι) (N D : ι → ℕ)
    (Y T : ι → ℝ) :=
  quotient R x Y (fun i => number G σ x (R.h i) (N i) (D i))
    (fun i => number G σ (Y i) (T i) (N i) (D i))

lemma numeric (hh : 0 < h) (ht : 0 < t) (hu : t ≤ 2*h)
    (h₁ : |a| < h^8) (h₂ : |b| < t^8) (he : h^8 ≤ A*|δ|) (hd : δ ≠ 0) :
    |period * (b-a) / δ| ≤ period*(2^8+1)*A := by
  rw [abs_div,div_le_iff₀ (abs_pos.mpr hd),abs_mul,abs_of_pos Meridian.positive]
  have hb := h₂.le.trans (pow_le_pow_left₀ ht.le hu 8)
  rw [mul_pow] at hb
  rw [mul_assoc period, mul_assoc period]
  apply mul_le_mul_of_nonneg_left _ Meridian.positive.le
  refine (abs_sub _ _).trans ?_
  linarith only [h₁,hb,he]

include H₀ in
lemma transferred : Limited R (transfer G σ x R N D Y T) := by
  obtain ⟨A,hA,ha⟩ := H₀.dist
  have hp := Meridian.positive
  refine ⟨period*(2^8+1)*A,by positivity,?_⟩
  filter_upwards [ha,R.pos,points H₀,inside_height H₀,H₀.first,H₀.second,apart H₀]
    with i hi hh he ht h₁ h₂ hd
  exact numeric hh he.2.1 (ht _ right_mem_uIcc).2 h₁ h₂ hi.1 hd

lemma combination (G : Block v P) (σ : Bool) (x : ℝ) (R : Regime ι) (N D : ι → ℕ)
    (Y T : ι → ℝ) (i : ι) :
    transfer G σ x R N D Y T i =
      mix σ (-4*slopes G false false x R N D Y T i - 2*slopes G true true x R N D Y T i)
        (-4*(slopes G false false x R N D Y T i + slopes G false true x R N D Y T i +
          slopes G true false x R N D Y T i)) := by
  cases σ <;>
    simp only [transfer,quotient,number,mix,coeffB,coeffC,ModeProduct.self,ModeProduct.joint,
      slopes,PoleOrder.sec,PoleInverse.amount,degree,force,SlowSource.rhs,Bool.false_eq_true,
      ↓reduceIte] <;> ring

lemma isolate (hv : Limited R V) (hw : Limited R W)
    (he : ∀ᶠ i in R.l, V i = mix σ (W i) (X i)) : Limited R X := by
  cases σ
  · refine (hw.sub hv).congr ?_
    filter_upwards [he] with i hi
    rw [hi]; simp [mix]
  refine (hv.sub hw).congr ?_
  filter_upwards [he] with i hi
  rw [hi]; simp [mix]

end Corner.PoleTest
