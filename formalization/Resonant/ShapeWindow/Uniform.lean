module
public import Resonant.ShapeWindow.Flat

@[expose] public noncomputable section
namespace Corner.ShapeWindow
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
open ShapeTail ShapeSum Away Mixed JetPull
variable {n m : ℕ}
variable {ι : Type} {R : Regime ι} {p : ι → Space} {u : ι → Slot}

def difference (P : Revolution) (ρ : ℝ) (S : ℕ → ShapeODE.Profile) (θ : Line)
    (α : ℕ → ℝ) (d : Data 3) (g : Placement) (U : Family 3) (k : ℕ) (h : ℝ) (q : Slot) :=
  logD k (fun t => raw P S θ α ρ t q.1 q.2.1 -
    observed d U (Function.uncurry (foot P ρ g)) (radius P ρ) t q) h

namespace Agreement
variable (H : Agreement v P K ρ S θ α d g Λ U)
include H

lemma cost (ht : Tube R u) (n k : ℕ) :
    Cost R true (fun i => iteratedFDeriv ℝ n
      (difference P ρ S θ α d g U k (R.h i)) (u i)) := by
  apply (time_cost (n := n) (k := k) (H.upgrade ht (n+k))).congr
  refine Eventually.of_forall fun i => congrArg (fun f => iteratedFDeriv ℝ n f (u i)) ?_
  funext w
  rw [difference,logD]
  apply congrArg (fun f => iteratedDeriv k f 0)
  funext t
  exact congrArg₂ (· - ·) rfl (observed_field d U _ _ R i t w)

theorem uniform (n k : ℕ) (J : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ w : Slot, |w.1| ≤ 2*Rlog h →
      ‖iteratedFDeriv ℝ n (difference P ρ S θ α d g U k h) w‖ ≤ h^J := by
  apply Isolate.along (R := JetPull.small)
    (P := fun h (w : Slot) => |w.1| ≤ 2*Rlog h)
  · exact Eventually.of_forall fun h => ⟨(0,0,0),by
      rw [abs_zero,Rlog]
      exact mul_nonneg (by norm_num) (sq_nonneg _)⟩
  intro u hu
  exact H.cost (R := JetPull.small) (u := u) hu n k J

theorem summed : Summed v (model P S θ α ρ) d Λ U (foot P ρ g) := by
  constructor
  · intro A hA z x φ
    rw [ShapeMatch.identify H.cal H.place H.label H.covers H.ref hA H.profile]
    rfl
  intro i j J _
  refine ⟨1,one_pos,?_⟩
  filter_upwards [H.uniform i j J] with h hh z hz x φ
  rw [one_mul]
  exact hh (z,x,φ) hz

end Agreement

end Corner.ShapeWindow
