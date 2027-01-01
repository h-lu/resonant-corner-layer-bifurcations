module
public import Resonant.Directional.Inputs

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ : ℝ}

lemma line_alter {g : Field N} (hg : Smooth B.d.closed g) {q v : X B} {b r : ℝ}
    (hs : LineAt (B := alter B hg) h q b v r) :
    LineAt (B := B) h q b v r := by
  have hf := hs.line.mode.fixed
  have hu := hs.line.mode.unit
  have ht := hs.line.mode.trivial
  have hb := hs.line.bound
  simp only [Crossing.Fixed,Forced,S_alter hg,pair_alter hg] at hf hu ht hb
  exact ⟨hs.time,hs.gap,⟨⟨hf,hu,ht⟩,hs.line.pos,hb⟩⟩

lemma Slice.line_at {d : Data N} (s : Slice B d U χ H L T t) :
    LineAt (B := B) (timeH H t) (potD B d U H t) (χ.b t) (vecD B χ t) (3*H^L/4) := by
  rw [s.pot_eq]
  exact line_alter s.mean (s.isolation (v := vecD B χ t) s.vec_real)
end Corner.Directional
