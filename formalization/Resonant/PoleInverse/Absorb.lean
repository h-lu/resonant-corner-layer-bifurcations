module
public import Resonant.PoleInverse.Solution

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

lemma absorb (hb : 0 ≤ B) (ha : 0 ≤ A) (hC : 0 ≤ C) (he : 0 < ε) (hx : 0 ≤ x)
    (hz : 0 ≤ z) (hh : y ≤ x+z) (ht : z ≤ C*(A+B*y))
    (hs : C*(A+B) ≤ ε/(1+ε)) :
    z ≤ ε*(1+x) := by
  have h₁ : A+B*y ≤ (A+B)*(1+x+z) := by
    linarith only [mul_le_mul_of_nonneg_left hh hb,mul_nonneg ha hx,mul_nonneg ha hz,hb]
  have h₂ := ht.trans (mul_le_mul_of_nonneg_left h₁ hC)
  rw [← mul_assoc] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h₃
  linarith only [h₃]

include hs in
lemma compare (hv : Calibrated v) (hd : Strip.Valid M h) (hz : Gap v M h m)
    (hw : Wide v M h m) (hc : Coercive S M h) (hh : h ≤ 1)
    (hu : Solution v M h m f u) (hu' : Solution v M' t m g w)
    (he : Sources f g δ A) (ha : 0 < A) (hb : 0 < B)
    (ht : Difference M h (operator S M' t m - operator S M h m) δ B)
    (hε : 0 < ε) (hi : loss S * |δ| / h^4 * (Real.sqrt period*A+B) ≤ ε/(1+ε)) :
    normE M h (w-u) ≤ ε * (1 + normE M h u) := by
  have hf := sub_rapid hu'.solved.1 hu.solved.1
  have hg : Rep (J S.A (w-u)) (solve v M' t m g - solve v M h m f) := by rw [map_sub]; exact hu'.represents.sub hu.represents
  have hp := hd.hp
  have hl := loss_pos S
  have hw' := ModeCut.nn M h w
  have hr := residual hu.eq hu'.eq he ht
  have h₁ := stable hs hv hd hz hw hc hh hf hg (by positivity) hr
  apply absorb hb.le (by positivity) (by positivity) hε (ModeCut.nn ..) (ModeCut.nn ..)
    (by simpa only [add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right] using PoleForm.triangle M h u (w-u)) _ hi
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h₁]

include H₀
lemma small (S : Scale) (ha : 0 < A) (hb : 0 < B) (hε : 0 < ε) :
    ∀ᶠ i in R.l, loss S * |Y i-x| / (R.h i)^4 * (Real.sqrt period*A+B) ≤ ε/(1+ε) := by
  obtain ⟨C,hC,hc⟩ := H₀.dist
  have ht := ((R.zero.const_mul C).const_mul (loss S)).mul_const (Real.sqrt period*A+B)
  rw [mul_zero,mul_zero,zero_mul] at ht
  have hl := loss_pos S
  filter_upwards [hc,R.pos,ht.eventually (ge_mem_nhds (by positivity :
    (0:ℝ) < ε/(1+ε)))] with i hi hp he
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hi.2 hl.le).trans_eq (by ring)

end Corner.PoleInverse
