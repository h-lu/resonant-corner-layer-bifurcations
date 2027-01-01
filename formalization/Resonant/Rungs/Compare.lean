module
public import Resonant.Rungs.Indices

@[expose] public noncomputable section
namespace Corner.Rungs
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}


lemma Ground.upper (G : Ground v S γ)
    (ho : Rayleigh.Ordered T (modeIndex n σ - 1) a) (M : Cylinder) (h : ℝ) :
    ∃ u, u ≠ 0 ∧ a * Rayleigh.mass u ≤ energy T u ∧
      energy (central S M h) u ≤ bulk v M h n * Rayleigh.mass u := by
  obtain ⟨P,R,rfl,rfl⟩ := ho
  apply cross_upper R (distinct n) (upper_index n σ)
  intro i
  rw [G.level (q := band n i) rfl]
  exact bulk_mono _ _ _ (bounded i)

lemma Ground.lower (G : Ground v S γ)
    (ho : Rayleigh.Ordered T (modeIndex n σ - 1) a) (M : Cylinder) (h : ℝ) :
    ∃ u, u ≠ 0 ∧ min γ (bulk v M h n) * Rayleigh.mass u ≤ energy (central S M h) u ∧
      energy T u ≤ a * Rayleigh.mass u := by
  obtain ⟨P,R,rfl,rfl⟩ := ho
  cases n with
  | zero =>
    apply cross_lower R (k := 0) (F := Fin.elim0) (Nat.zero_le _)
    exact fun _ hx => False.elim (Nat.not_lt_zero _ (G.small hx).2)
  | succ n =>
    apply cross_lower R (F := band n) (lower_index n σ)
    intro q hq
    exact includes _ (G.small hq).1 (Nat.lt_succ_iff.mp (G.small hq).2)

theorem exact_value (G : Ground v S γ)
    (ho : Rayleigh.Ordered (central S M h) (modeIndex n σ - 1) a)
    (he : a < γ ∨ bulk v M h n ≤ γ) :
    a = bulk v M h n := by
  obtain ⟨u,hu,h₁,h₂⟩ := G.upper ho M h
  obtain ⟨w,hw,h₃,h₄⟩ := G.lower ho M h
  have hl := le_of_mul_le_mul_right (h₃.trans h₄) (mass_pos hw)
  refine le_antisymm (le_of_mul_le_mul_right (h₁.trans h₂) (mass_pos hu)) ?_
  rcases he with ha|ha
  · exact (min_le_iff.mp hl).resolve_left ha.not_ge
  rwa [min_eq_right ha] at hl


end Corner.Rungs
