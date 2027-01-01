module
public import Resonant.SlowEnergy.Base

@[expose] public noncomputable section
namespace Corner.SlowEnergy
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}
open Strip
open Rungs (Ground weight_nn)
open Words (cell comm slope)
variable {I J : Axis} {F G : Strip.Field} {q s D : ℝ} {p : Plane}

def delta (n : ℕ) (F : Strip.Field) := (slope .angle)^[n] F

def change (S : Scale) (M : Cylinder) (h : ℝ) (k : ℕ) (w u : Wave) :=
  ∑ i : Axis, ∑ j : Axis, cell (delta k (Strip.correction S M h i j)) i j w u

lemma angular (hF : Words.Multiplier F) (hw : rapidWave w) (hu : rapidWave u)
    (i j : Axis) :
    cell F i j (dx w) u + cell F i j w (dx u) = -cell (slope .angle F) i j w u := by
  change comm .angle (cell F i j) w u = _
  rw [Words.comm_cell hF _ _ _ hw hu]
  simp [Words.defect]

lemma stationary (hF : Words.Multiplier F) (h₀ : slope .angle F = 0)
    (hw : rapidWave w) (hu : rapidWave u) (i j : Axis) :
    cell F i j (dx w) u + cell F i j w (dx u) = 0 := by
  rw [angular hF hw hu,h₀,cell,show asWave (0:Strip.Field) = 0 by funext z x; simp [asWave],
    zero_mul,bracket_zero (Words.part_rapid _ hw),neg_zero]

lemma invariant (hw : rapidWave w) (hu : rapidWave u) (v : Normal) (S : Scale)
    (M : Cylinder) (h : ℝ) :
    free v S M h (dx w) u + free v S M h w (dx u) = 0 := by
  have ht := stationary Words.one (by
    funext p
    change fderiv ℝ (fun _ : Plane => (1:ℝ)) p _ = _
    rw [fderiv_const_apply]; rfl) hw hu
  have hg : Words.Multiplier (GraphBounds.wall S 0) := by
    unfold GraphBounds.wall
    simp only [iteratedDeriv_zero]
    exact Words.confining S
  have hh := stationary hg (by rw [GraphBounds.dz_wall]; rfl) hw hu 0 0
  have hs : bracket (dx w) u + bracket w (dx u) = 0 := Words.skew .angle hw hu
  rw [free,free,eq_neg_of_add_eq_zero_left (ht 1 1),eq_neg_of_add_eq_zero_left (ht 2 2),
    eq_neg_of_add_eq_zero_left hh,eq_neg_of_add_eq_zero_left hs]
  simp only [mul_neg,← neg_add,neg_add_cancel]

lemma delta_eq (F : Strip.Field) (k : ℕ) :
    delta (k+1) F = slope .angle (delta k F) := Function.iterate_succ_apply' .. 

lemma slab (hF : Slab h F) (k : ℕ) : Slab h (delta k F) := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    rw [delta_eq,show slope .angle (delta k F) = GroundForm.alongX (delta k F) from
      (funext (GroundForm.alongX_eq ih)).symm]
    exact GroundForm.tangential ih

lemma derivative (hd : Strip.Valid M h) (hw : rapidWave w) (hu : rapidWave u)
    (S : Scale) (k : ℕ) :
    change S M h k (dx w) u + change S M h k w (dx u) = -change S M h (k+1) w u := by
  simp only [change,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [delta_eq]
  exact angular (Words.simple (slab (hd.corrected ..) _)) hw hu i j

end Corner.SlowEnergy
