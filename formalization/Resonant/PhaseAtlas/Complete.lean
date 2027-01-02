module
public import Resonant.PhaseAtlas.Atlas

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

lemma zero_injective (k : ℕ) : Function.Injective (zero k) := by
  intro q p he
  exact congrArg (fun u : PhaseBox k => (⟨u.1,u.2.1⟩ : Angles)) he

namespace Atlas
variable (h : Atlas Φ W r δ z tor t B C A₀)
include h

lemma bijective :
    BijOn (value A₀) {q | Critical tor t B C (restrict A₀ Φ tor t B C) q}
      (EndCriteria.roots W r \ {z}) := by
  have hmem (q : Angles) (hq : Critical tor t B C (restrict A₀ Φ tor t B C) q) :
      zero k q ∈ box k tor t B C δ :=
    ⟨hq.1,hq.2.1,by change ‖(0:E (k-phaseDim q.1))‖ < δ; simpa using h.pos⟩
  refine ⟨?_,?_,?_⟩
  · intro q hq
    have ht := (h.piece q.1 hq.1).tube q.2 0 (by simpa using h.pos)
    exact ⟨⟨ht.2.2.1.le,(h.critical hq.1 hq.2.1).mp hq⟩,ht.2.2.2.1⟩
  · intro q hq p hp he
    exact zero_injective k (h.inj (hmem q hq) (hmem p hp) he)
  · intro x hx
    obtain ⟨q,ha,hf,he⟩ := h.onto x hx
    exact ⟨q,(h.critical ha hf).mpr (he.symm ▸ hx.1.2),he⟩

theorem complete (hp : Potential Φ W r) (hz : NearZero.Center W d t z)
    (hm : z ∈ EndCriteria.roots W r) : EndCriteria.Reduced Φ W tor t r B C := by
  refine ⟨z,hm,hz.2.2.2,_,h.smooth,value A₀,h.reduction,h.bijective,fun q hq => ?_⟩
  have hi := hq.1
  have he : restrict A₀ Φ tor t B C q.1 = energy Φ (Function.uncurry (A₀ q.1)) :=
    ite_eq_left hi
  have hc := hq.2.2
  rw [he] at hc ⊢
  exact (h.piece q.1 hi).inertia h.pos hp hc

end Atlas

end Corner.PhaseAtlas
