module
public import Resonant.Plumb.Testing

@[expose] public noncomputable section
namespace Corner.Plumb
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
open Gauge Lens OuterPath Weave FirstTrace
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}
variable {N : ℕ} {M : Setup N} {b : ι → Probe M} {L A : ℝ}
    {p : Probe M} {u : Piece N} {v : Normal} {P : Product M v}
    {d : Data N} {y : E N} {s r t h : ℝ} {c : Sample.Path N} {R : Set (E N)}


def potentialOf (u : Piece N) : Piece N := fun a D => Corner.Z a.d (u a D)

lemma potential_bound (hu : Cost b expo 0 u) : Cost b expo (-1) (potentialOf u) := by
  have ht := ((hu.sub (Cost.mean b expo_pos.le)).scalar 2).times
    (Cost.power b expo (-1)) (C := -1) (by simp)
  refine ht.congr (Same.positive fun p z hz => ?_)
  simp [Probe.read,potentialOf,Corner.Z,Lens.coeff,fixedField,meanField,realPower,Real.rpow_neg hz.le,div_eq_mul_inv]

variable (P : Product M v)

def errors (P : Product M v) (j : ℕ) : Refs N :=
  fun d D => logs j (residual d (P.U d D))

def potentials (P : Product M v) (j : ℕ) : Refs N :=
  fun d D => logs j (Corner.Z d (P.U d D))

lemma errors_eq (j : ℕ) : Represents (logPiece j (residualOf P.f)) (errors P j) := by
  intro a D
  rw [errors,Product.U,family_site]; rfl

lemma potentials_eq (j : ℕ) : Represents (logPiece j (potentialOf P.f)) (potentials P j) := by
  intro a D
  rw [potentials,Product.U,family_site]; rfl

lemma residual (P : Product M v) : UniformResidual M.P.S M.P.Y P.U := by
  intro j l K _
  obtain ⟨C,hC,hb⟩ := Test.closed_bound (errors_eq P j)
    ((P.error (K+expo*(l+1:ℝ))).logarithm j) l
  refine ⟨C,hC,?_⟩
  filter_upwards [RefBuild.small] with h hh d hd D hD x hx
  have ht := hb ⟨d,hd,D,hD,x,hx,h,hh.1,hh.2.le⟩
  rw [add_sub_cancel_right] at ht
  exact ht

lemma potential (P : Product M v) : UniformPotential M.P.S M.P.Y P.U := by
  intro j l
  obtain ⟨C,hC,hb⟩ := Test.closed_bound (potentials_eq P j)
    ((potential_bound P.bound).logarithm j) l
  let D := max C (1+expo*(l+1:ℝ))
  refine ⟨D,lt_max_of_lt_left hC,?_⟩
  filter_upwards [RefBuild.small] with h hh d hd S hS x hx
  let i : Test M := ⟨d,hd,S,hS,x,hx,h,hh.1,hh.2.le⟩
  refine relax (hb i) ?_
  change C*h^((-1:ℝ)-expo*(l+1:ℝ)) ≤ D*h^(-D)
  exact mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2.le
    (by linarith [show 1+expo*(l+1:ℝ) ≤ D from le_max_right ..]))
      (Real.rpow_nonneg hh.1.le _) (le_trans hC.le (le_max_left ..))

end Corner.Plumb
