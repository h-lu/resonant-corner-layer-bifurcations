module
public import Resonant.SpinForm.Compare

@[expose] public noncomputable section
namespace Corner.SpinForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian Strip
open ModeCut (normE normE_sq)
open ModeProduct (solve moment)
open PoleSource (Pair Sources)
open PoleForm (Coercive cost cost_pos Difference)
open PoleInverse (Solution)
open Quartic (Gap Allowed)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {S : Scale} {u w : graph S.A} {f g : Wave} {Q : Op S}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
open SlowSource (rhs partner)
open PoleGap (degree)
open SpinCenter (Values)
variable {ξ ζ : Wave}
open SpinMoment (lag Stable)
open ShapeStrip (Block)
open Rayleigh (energy)
open PoleSource (Control)
open SpinCenter (band)
variable {P : Revolution} {G : Block v P} {x y z s : ℝ}

def factor (h t : ℝ) := lag h t*(t/h+1)

lemma split (hh : 0 < h) (t : ℝ) (M : Cylinder) (m : ℕ) (u : graph S.A) :
    energy (operator S M t m - operator S M h m) u =
      PoleForm.main M h (factor h t) (factor h t*(h*m)^2) u +
        (energy (Strip.patch S M t) u - energy (Strip.patch S M h) u) := by
  have he : energy (operator S M t m - operator S M h m) u =
      energy (operator S M t m) u - energy (operator S M h m) u := by
    rw [energy,sub_apply,inner_sub_right,Complex.sub_re]; rfl
  rw [he,PoleForm.expand,PoleForm.expand,Rungs.central_eq,Rungs.central_eq,
    PoleForm.main,GroundBand.angularEnergy,factor,lag]
  field_simp
  ring

def price (B : ℝ) := 3*(1+B)+2

lemma form (hd : Strip.Valid M h) (hd' : Strip.Valid M t)
    (hh : h ∈ Ioo (0:ℝ) (1/4)) (ht : t ∈ band h)
    (he : ∀ y ∈ band h, Patch S M y) (hm : (h*m)^2 ≤ B) :
    Difference M h (operator S M t m - operator S M h m) (lag h t) (price B) := by
  have hy := SpinCenter.small (show h ∈ Ioo (0:ℝ) (1/2) from ⟨hh.1,by linarith [hh.2]⟩) ht
  have hf : |factor h t| ≤ |lag h t| * 3 := by
    have hp := hd.hp
    have hq := hd'.hp
    rw [factor,abs_mul,abs_of_pos (by positivity : 0 < t/h+1)]
    exact mul_le_mul_of_nonneg_left (by linarith [(div_lt_iff₀ hp).mpr hy.2]) (abs_nonneg _)
  apply PoleForm.cross (PoleForm.symmetric_sub (hd'.symm S m) (hd.symm S m))
  intro u
  rw [split hd.hp]
  apply (abs_add_le ..).trans
  have hw := Rungs.weight_nn M h u
  apply (add_le_add (PoleForm.main_bound ..) (move hh ht he u)).trans
  rw [abs_mul (factor h t),abs_of_nonneg (sq_nonneg (h*m))]
  unfold price
  linarith only [mul_le_mul_of_nonneg_right hf hw, mul_le_mul_of_nonneg_right
    (mul_le_mul hf hm (sq_nonneg _) (by positivity)) hw]

end Corner.SpinForm
