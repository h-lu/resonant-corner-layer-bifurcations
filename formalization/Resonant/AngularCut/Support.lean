module
public import Resonant.AngularCut.Error

@[expose] public noncomputable section
namespace Corner.AngularCut
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}
open GroundSlice
open SmallEnergy
variable {u' w' w'' f' : graph S.A} {R : Strip.Field}

/-- Values of the cutoff on a test and its angular derivative. -/
def Fixed (F : Line) (d : ℝ → ℂ) :=
  ∀ x, d x ≠ 0 ∨ deriv d x ≠ 0 → F x = 1 ∧ deriv F x = 0

lemma slot_fixed (H : Window F) (hd : Circular d) (hg : Rep (J S.A g) (pureWave S d))
    (ha : Fixed F d) (i : Axis) :
    act F (slot S i g) = slot S i g ∧ act (deriv F) (slot S i g) = 0 := by
  have hr := GroundForm.tensor_slot hd hg i
  have he (x : ℝ) : GroundForm.circle d i x ≠ 0 → F x = 1 ∧ deriv F x = 0 := by
    unfold GroundForm.circle
    split
    · exact fun hx => ha x (Or.inr hx)
    exact fun hx => ha x (Or.inl hx)
  constructor
  · refine (H.rep hr).eq ?_
    convert hr using 1
    funext z x
    by_cases hx : GroundForm.circle d i x = 0
    · simp [point,tensor,Meridian.angular,hx]
    rw [point,(he x hx).1,Complex.ofReal_one,one_mul]
  refine (H.first.rep hr).eq ?_
  convert (Meridian.Rep.zero : Rep 0 0) using 1
  funext z x
  by_cases hx : GroundForm.circle d i x = 0
  · simp [point,tensor,Meridian.angular,hx]
  simp [point,(he x hx).2]

lemma pairing (H : Window F) (hd : Circular d) (hg : Rep (J S.A g) (pureWave S d))
    (ha : Fixed F d) (hu : Mask F u u') :
    ⟪J S.A g,J S.A u'⟫_ℂ = ⟪J S.A g,J S.A u⟫_ℂ := by
  have hx : act F (J S.A g) = J S.A g := (slot_fixed H hd hg ha 0).1
  rw [hu.val,← H.move,hx]

lemma patch_pair (H : Window F) (hd : Circular d) (hg : Rep (J S.A g) (pureWave S d))
    (ha : Fixed F d) (hu : Mask F u u') (hv : Valid M h) :
    cross (patch S M h) g u' = cross (patch S M h) g u := by
  have he (i j : Axis) (R : Strip.Field) (hr : Good R) :
      ⟪g,entry S R i j u'⟫_ℂ = ⟪g,entry S R i j u⟫_ℂ := by
    obtain ⟨h₁,h₂⟩ := slot_fixed H hd hg ha i
    rw [entry_pair,entry_pair,hu.slot_eq j,map_add,inner_add_right,← H.commutes hr,← H.move,h₁]
    split
    · rw [← H.first.commutes hr,← H.first.move,h₂,inner_zero_left,add_zero]
    rw [map_zero,inner_zero_right,add_zero]
  simp only [GroundBand.cross,patch,sum_apply,inner_sum,fun i j => he i j _ (hv.corrected S i j).good]

end Corner.AngularCut
