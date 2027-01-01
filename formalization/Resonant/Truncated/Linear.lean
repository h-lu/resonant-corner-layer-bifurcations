module
public import Resonant.Truncated.Exterior

@[expose] public noncomputable section
namespace Corner.Truncated
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open Harmonics Ripple Pencil TransportFlow
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {Z : Peel.Entries} {A : RaySeries.Terms} {e : RaySeries.Shifts} {P : RaySeries.Powers}
  {B D : ℝ → Wave} {Q : Action} {i j n m l : ℕ} {h k C b t a z x : ℝ}
  {f g u w : Wave} {q : Window v M} {X Y : Window v M → Wave}
  {d r : Window v M → ℂ} {I J : Axis} {α β : ℂ}


lemma rapid_eval {F : ℕ → Wave} (hF : ∀ i, rapidWave (F i)) (n : ℕ) (α : ℂ) :
    rapidWave (Triangular.eval n α F) :=
  sum_rapid _ fun _ _ => smul_rapid (hF _) _

section
variable {E : Type} [AddCommGroup E] [Module ℂ E] {R : Wave → E}

structure Linear (R : Wave → E) : Prop where
  add : ∀ {f g}, rapidWave f → rapidWave g → R (f+g) = R f + R g
  scale : ∀ {f}, rapidWave f → ∀ a : ℂ, R (a • f) = a • R f

lemma Linear.zero (hR : Linear R) : R 0 = 0 := by simpa using hR.scale zero_rapid 0

lemma Linear.eval (hR : Linear R) {F : ℕ → Wave} (hF : ∀ i, rapidWave (F i)) (n : ℕ) (α : ℂ) :
    R (Triangular.eval n α F) = Triangular.eval n α (fun i => R (F i)) := by
  induction n with
  | zero => simp [Triangular.eval,hR.zero]
  | succ n ih =>
    rw [Triangular.succ,Triangular.succ,hR.add (rapid_eval hF n α) (smul_rapid (hF _) _),
      ih,hR.scale (hF _)]

end

lemma radial_linear (v : Normal) : Linear (radial v) :=
  ⟨fun hf hg => radial_add v hf hg,fun hf => radial_scale v hf⟩

lemma operator_linear (hQ : Operator Q) (k : ℝ) : Linear (Q k) :=
  ⟨fun hf hg => hQ.add hf hg k,fun hf => hQ.scale hf k⟩

lemma bracket_linear (hf : rapidWave f) : Linear (bracket f) :=
  ⟨fun hg hu => Quartic.bracket_add hf hg hu,fun hg => Quartic.bracket_mul hf hg⟩


end Corner.Truncated
