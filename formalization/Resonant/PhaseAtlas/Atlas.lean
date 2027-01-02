module
public import Resonant.PhaseAtlas.Piece

@[expose] public noncomputable section
namespace Corner.PhaseAtlas
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open NearZero
variable {θ α : E m} {v y₀ : E n} {Y : E m → E n → E n}
    {P : E m → E n → E k} {γ : E m → E n} {L : E n →L[ℝ] E n}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalGraph
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : E m × E n → ℝ} {U : E m × E n → E k} {W : E k → E k}
variable {R : ℝ} {M : E n →L[ℝ] E n}
variable {D : PhaseFiber.Family k m n}
open PhaseSection
variable {z : E k}
open PhaseFiber CircleFrame
variable {A₀ : PhaseCoords k} {i : Fin 3} {q : Angles}

def box (k : ℕ) (tor : Bool) (t B C δ : ℝ) :=
  {p : PhaseBox k | Active tor t B C p.1 ∧ Fundamental p.2.1 ∧ ‖p.2.2‖ < δ}

def point (A₀ : PhaseCoords k) (p : PhaseBox k) := A₀ p.1 p.2.1 p.2.2
def zero (k : ℕ) (q : Angles) : PhaseBox k := ⟨q.1,q.2,0⟩
def value (A₀ : PhaseCoords k) (q : Angles) := point A₀ (zero k q)

def restrict (A₀ : PhaseCoords k) (Φ : E k → ℝ) (tor : Bool) (t B C : ℝ) : PhaseEnergy :=
  fun i => if Active tor t B C i then energy Φ (Function.uncurry (A₀ i)) else 0

structure Atlas (Φ : E k → ℝ) (W : E k → E k) (r δ : ℝ) (z : E k)
    (tor : Bool) (t B C : ℝ) (A₀ : PhaseCoords k) : Prop where
  pos : 0 < δ
  piece : ∀ i, Active tor t B C i → Piece Φ W r δ (correction tor B C i) z (A₀ i)
  inj : InjOn (point A₀) (box k tor t B C δ)
  onto : ∀ x ∈ EndCriteria.roots W r \ {z}, ∃ q : Angles,
    Active tor t B C q.1 ∧ Fundamental q.2 ∧ value A₀ q = x

namespace Atlas
variable (h : Atlas Φ W r δ z tor t B C A₀)
include h

lemma smooth : OnPhases (restrict A₀ Φ tor t B C) := by
  intro i
  unfold restrict
  split
  · rename_i hi
    have H := h.piece i hi
    refine ⟨H.sheet.regular,fun j θ => ?_⟩
    change Φ (A₀ i (θ + _) 0) = Φ (A₀ i θ 0)
    rw [H.periodic j θ]
  · exact ⟨contDiff_const,fun _ _ => rfl⟩

lemma reduction :
    PhaseReduction Φ W tor t r B C z (restrict A₀ Φ tor t B C) (value A₀) := by
  refine ⟨δ,h.pos,A₀,h.inj,fun i hi => ?_⟩
  have H := h.piece i hi
  refine ⟨H.periodic,fun θ => ?_⟩
  unfold restrict
  rw [ite_eq_left hi]
  exact ⟨rfl,rfl,H.normal θ,H.sheet.critical θ,H.tube θ⟩

lemma critical (ha : Active tor t B C q.1) (hf : Fundamental q.2) :
    Critical tor t B C (restrict A₀ Φ tor t B C) q ↔ W (value A₀ q) = 0 := by
  have H := h.piece q.1 ha
  unfold Critical restrict
  rw [ite_eq_left ha,H.sheet.critical q.2]
  exact ⟨fun h => h.2.2,fun h => ⟨ha,hf,h⟩⟩

end Atlas

end Corner.PhaseAtlas
