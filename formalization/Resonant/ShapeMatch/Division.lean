module
public import Resonant.ShapeMatch.Model

@[expose] public noncomputable section
namespace Corner.ShapeMatch
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {Λ : Set (E 3)} {U : Family 3} {A : Coeff 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ}
open ShapePlace
open JetPull (Slot)
open ShapeLap
open ShapeTaylor (trunc trunc_at trunc_next trunc_zero)
variable {W V T : ℝ → Line} {u : Line} {p : Slot}

lemma extract (hW : ∀ᶠ h in small, ContDiffAt ℝ ∞ (W h) x)
    (hV : ∀ h, ContDiffAt ℝ ∞ (V h) x) (hu : ContDiffAt ℝ ∞ u x)
    (he : ∀ h t, T h t = 2 * (W h t - V h t - h^j * u t))
    (hT : Limit j (fun h => iteratedDeriv k (T h) x) 0) :
    Limit j (fun h => iteratedDeriv k (W h) x - iteratedDeriv k (V h) x)
      (iteratedDeriv k u x) := by
  have hh := (hT.zero_left (tendsto_const_nhds (x := (2:ℝ)⁻¹))).add
    (ShapeLimit.monomial j (iteratedDeriv k u x))
  rw [zero_add] at hh
  apply hh.congr
  filter_upwards [hW] with h hd
  have heq : T h = fun t => 2 * ((W h - V h) - (fun y => h^j * u y)) t := funext (he h)
  have h₁ : ContDiffAt ℝ k (W h) x := hd.of_le (by simp)
  have h₂ : ContDiffAt ℝ k (V h) x := (hV h).of_le (by simp)
  have h₃ : ContDiffAt ℝ k (fun y => h^j * u y) x :=
    (contDiffAt_const.mul hu).of_le (by simp)
  rw [heq,iteratedDeriv_const_mul_field,iteratedDeriv_sub (f := W h - V h) (h₁.sub h₂) h₃,
    iteratedDeriv_sub h₁ h₂,iteratedDeriv_const_mul_field]
  ring

structure Step (v : Normal) (P : Revolution) (ρ : ℝ) (d : Data 3) (g : Placement)
    (Λ : Set (E 3)) (U : Family 3) (A : Coeff 3) (S : ℕ → ShapeODE.Profile) (j : ℕ) : Prop where
  placement : Realization P ρ d g
  ref : Reference v d Λ U
  expanded : Expansion v d Λ U A
  profile : Profiles v P S
  lower : ∀ i < j, ∀ x φ, A i (foot P ρ g x φ) = S i (ρ,x)

def difference (P : Revolution) (ρ : ℝ) (g : Placement) (A : Coeff 3)
    (S : ℕ → ShapeODE.Profile) (j : ℕ) (x φ : ℝ) := A j (foot P ρ g x φ) - S j (ρ,x)

namespace Step
variable (H : Step v P ρ d g Λ U A S j)
include H

lemma divide (h s x φ : ℝ) :
    jetError d U A j h (foot P ρ g x φ) s =
    2 * (values P ρ d g U h s x φ - approx S j ρ h s x -
      h^j * difference P ρ g A S j x φ s) := by
  have he : (∑ i ∈ Finset.range j, h^i * A i (foot P ρ g x φ) s) =
      trunc j S (ρ,x) s h := by
    rw [trunc_at]
    exact Finset.sum_congr rfl fun i hi => by rw [H.lower i (Finset.mem_range.mp hi)]
  rw [jetError,Finset.sum_range_succ,he,approx,trunc_next,difference,Pi.sub_apply,
    values,sample,Locality.stateAt,Z]
  ring

end Step

end Corner.ShapeMatch
