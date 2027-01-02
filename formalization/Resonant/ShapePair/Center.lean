module
public import Resonant.PairContour.Mean

@[expose] public noncomputable section
namespace Corner.ShapePair
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
open Rungs ShapeSpeed
open Passage (ix)
variable {A E : ℝ} {Q : Problem S} {R : Resolution Q} {N : ℕ}

lemma center_cell (H : ShapeSpeed.Control B S (ρ,h) γ C D)
    (hz : meanLevel (B.levels ρ) h n m = 0) :
    |cell v (B.Y ρ) h n m| ≤ γ/8 := by
  have W := H.window H.ordered (B.beta H.inside)
  have he (s : Bool) := capped W.rel W.tiny W.ground (right_mem_Icc.mpr zero_le_one)
    (W.read n m s)
  rw [meanLevel] at hz
  have hm : min γ (cell v (B.Y ρ) h n m) ≤ γ/8 := by
    linarith only [he false,he true,hz,W.narrow]
  have hu := (min_le_iff.mp hm).resolve_left (by linarith only [H.ground.pos])
  have ht (s : Bool) := Rungs.close W.rel W.tiny W.ground (right_mem_Icc.mpr zero_le_one)
    (W.read n m s) (hu.trans (by linarith only [H.ground.pos]))
  exact abs_le.mpr ⟨by linarith only [abs_le.mp (ht false),abs_le.mp (ht true),hz,W.narrow],hu⟩

lemma center_near (H : ShapeSpeed.Control B S (ρ,h) γ C D)
    (hz : meanLevel (B.levels ρ) h n m = 0) :
    NearEnergy v (B.Y ρ) (B.levels ρ) (γ/8) h n m := by
  refine ⟨Or.inl rfl,Or.inl ?_⟩
  rw [compare_eq (B.beta H.inside)]
  exact center_cell H hz

lemma cell_bound (H : ShapeSpeed.Control B S (ρ,h) γ C D)
    (hb : cell v (B.Y ρ) h n m ≤ γ/2) (s : Bool) :
    |B.levels ρ h n m s - cell v (B.Y ρ) h n m| ≤ coefficient S γ C * h^2 := by
  apply H.estimate (OpTime.ordered H.ground.potential H.valid (H.ordered n m s))
  unfold cell at hb
  linarith only [hb,sq_nonneg (h*m)]

lemma center_bound (H : ShapeSpeed.Control B S (ρ,h) γ C D)
    (hz : meanLevel (B.levels ρ) h n m = 0) :
    |cell v (B.Y ρ) h n m| ≤ coefficient S γ C * h^2 := by
  have he (s : Bool) := cell_bound H ((abs_le.mp (center_cell H hz)).2.trans
    (by linarith only [H.ground.pos])) s
  rw [meanLevel] at hz
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (he false),abs_le.mp (he true),hz]

lemma cell_large (H : ShapeSpeed.Control B S (ρ,h) γ C D)
    (hb : γ/2 ≤ cell v (B.Y ρ) h n m) (s : Bool) :
    3*γ/8 ≤ B.levels ρ h n m s := by
  have W := H.window H.ordered (B.beta H.inside)
  have he := capped W.rel W.tiny W.ground (right_mem_Icc.mpr zero_le_one) (W.read n m s)
  have hl := le_min (half_le_self H.ground.pos.le) hb
  linarith only [hl,he,W.narrow]

end Corner.ShapePair
