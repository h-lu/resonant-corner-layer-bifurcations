module
public import Resonant.GroundBand.Lower

@[expose] public noncomputable section
namespace Corner.GroundBand
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T U : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}

def coefficient (S : Scale) (γ C : ℝ) := loss C (margin S γ) * Rungs.radius S γ

lemma compare_eq (hb : betaZero v M = 0) (h : ℝ) (n m : ℕ) :
    waveCompare v M h n m = cell v M h n m := by
  simp [waveCompare,hb,avg,cell,bulk]

structure LevelAt (v : Normal) (S : Scale) (M : Cylinder) (h γ C a : ℝ) (n m : ℕ) : Prop
    extends Comparison v S M h γ C where
  low : |cell v M h n m| ≤ γ/4
  level : |a| ≤ γ/2
  bound : |a - cell v M h n m| ≤ coefficient S γ C * h^2

namespace Comparison
variable (H : Comparison v S M h γ C)
include H

lemma coefficient_pos : 0 < coefficient S γ C :=
  mul_pos (loss_pos H.sharp.pos (margin_pos H.ground)) (radius_pos H.ground)

theorem near (hl : ∀ n m s, COrdered v M h m (modeIndex n s) (L h n m s))
    (hb : betaZero v M = 0) (hc : c ≤ γ/8) (hn : NearEnergy v M L c h n m) (s : Bool) :
    LevelAt v S M h γ C (L h n m s) n m := by
  have D := H.window hl hb
  have he := D.near hc hn
  have ho := D.read n m s
  rw [endpoint] at ho
  have hu := D.both hc hn s
  refine ⟨H,he,?_,H.estimate ho ?_⟩
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp hu,abs_le.mp he,D.narrow,H.ground.pos]
  unfold cell at he
  linarith only [(abs_le.mp he).2,sq_nonneg (h*m),H.ground.pos]

end Comparison

theorem close (H : Comparison v S M h γ C)
    (hl : ∀ n m s, COrdered v M h m (modeIndex n s) (L h n m s))
    (hb : betaZero v M = 0) (hc : c ≤ γ/8) (hn : NearEnergy v M L c h n m) (s : Bool) :
    |L h n m s - waveCompare v M h n m| ≤ coefficient S γ C * h^2 := by
  rw [compare_eq hb]
  exact (H.near hl hb hc hn s).bound

end Corner.GroundBand
