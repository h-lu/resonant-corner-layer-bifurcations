module
public import Resonant.CircleNormal.Control

@[expose] public noncomputable section
namespace Corner.CircleAtlas
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
variable {θ φ ρ₀ ν : E 1} {z w₀ : E 2} {R : ℝ}
open CircleFrame PhaseFiber PhaseAtlas RootAnnulus
variable {v u₀ : E 1} {W₀ F₀ G₀ : E 2 → E 2} {Φ₀ : E 2 → ℝ} {γ : E 1 → E 1}
open CircleNormal
variable {L₀ : E 1 →L[ℝ] E 1} {P : E 1 → E 1 → E 2}

def coords (P : E 1 → E 1 → E 2) : PhaseCoords 2 :=
  Fin.cases (motive := fun i : Fin 3 => E (phaseDim i) → E (2-phaseDim i) → E 2)
    P (fun _ _ _ => 0)

lemma first {i : Fin 3} (h : Active false t 0 0 i) : i = (0:Fin 3) := by
  simp only [Active,Bool.false_eq_true,ite_false] at h
  exact Fin.ext h.1

lemma active (ht : t < 0) : Active false t 0 0 0 := by simp [Active,ht]

lemma inj (h : NormalGraph.Solution ((circle R).field F₀) γ d) (hd : d < R) :
    InjOn (point (coords ((circle R).chart γ))) (box 2 false t 0 0 (d/2)) := by
  rintro ⟨i,θ,v⟩ hi ⟨j,φ,w⟩ hj he
  obtain rfl := first hi.1
  obtain rfl := first hj.1
  have hv := (Solution_bound h hi.2.2 θ).trans hd
  have hw := (Solution_bound h hj.2.2 φ).trans hd
  obtain ⟨rfl,hv'⟩ := CircleNormal.unique hi.2.1 hj.2.1 hv hw he
  have hh := add_left_cancel hv'
  change v = w at hh
  subst w
  rfl

lemma assemble (ht : t < 0) (hd : d < R/2) (hz : ‖z‖ < R/2)
    (h : Graph (circle R) γ Φ₀ W₀ F₀ G₀ L₀ a d r ε 0)
    (hc : ∀ x ∈ EndCriteria.roots W₀ r \ {z}, |‖x‖ - R| < d) :
    Atlas Φ₀ W₀ r (d/2) z false t 0 0 (coords ((circle R).chart γ)) := by
  refine ⟨half_pos h.pos,?_,inj h.solution (by linarith [h.pos]),?_⟩
  · intro i hi
    obtain rfl := first hi
    exact of_graph h le_rfl (fun θ v hv => away hz θ (hv.trans hd))
  · intro x hx
    obtain ⟨θ,v,hθ,hv,he⟩ := cover (hc x hx)
    exact ⟨⟨0,θ⟩,active ht,hθ,h.capture hx.1.2 hv.le he⟩

end Corner.CircleAtlas
