module
public import Resonant.PairAtlas.Region
public import Resonant.AxisBlock.Normal
public import Resonant.PhaseAtlas.Complete

@[expose] public noncomputable section
namespace Corner.PairAtlas
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open PairAxes CircleFrame PhaseFiber
variable {D E₀ : PairAxes.Two} {U₀ : Axes k m n}
    {θ φ : E 1} {v w₀ : E 3} {ξ η : E 4} {u₁ u₂ : E 2} {R : ℝ}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {α β σ τ : E 2} {ξ₀ η₀ : E 1}
open RadialPair (grid)
open PairRegime PairGaps PhaseAtlas
variable {z : Item}
variable {γ₀ γ₁ : E 1 → E 3} {γ₂ : E 2 → E 2} {i : Fin 3}

structure Bundle (z : Item) (d : ℝ) (γ₀ γ₁ : E 1 → E 3) (γ₂ : E 2 → E 2) : Prop where
  gaps : Gaps z d
  first : z.t < 0 → AxisBlock.Solved z.D z d γ₀
  second : z.t < 0 → AxisBlock.Solved (AxisPlanes.flip z.D) z d γ₁
  mixed : z.t*(z.B+z.C) < 0 → TwinBlock.Solved z d γ₂

lemma bundle (h : Gaps z d) : ∃ γ₀ γ₁ γ₂, Bundle z d γ₀ γ₁ γ₂ := by
  have hf : ∃ γ, z.t < 0 → AxisBlock.Solved z.D z d γ := by
    by_cases ht : z.t < 0
    · obtain ⟨γ,hγ⟩ := AxisBlock.graph z.D h ht rfl
      exact ⟨γ,fun _ => hγ⟩
    exact ⟨0,fun hh => (ht hh).elim⟩
  have hs : ∃ γ, z.t < 0 → AxisBlock.Solved (AxisPlanes.flip z.D) z d γ := by
    by_cases ht : z.t < 0
    · obtain ⟨γ,hγ⟩ := AxisBlock.graph (AxisPlanes.flip z.D) h ht rfl
      exact ⟨γ,fun _ => hγ⟩
    exact ⟨0,fun hh => (ht hh).elim⟩
  obtain ⟨γ₀,h₀⟩ := hf
  obtain ⟨γ₁,h₁⟩ := hs
  by_cases ht : z.t*(z.B+z.C) < 0
  · obtain ⟨γ,hγ⟩ := TwinBlock.graph h ht
    exact ⟨γ₀,γ₁,γ,h,h₀,h₁,fun _ => hγ⟩
  exact ⟨γ₀,γ₁,0,h,h₀,h₁,fun hh => (ht hh).elim⟩

def coords (z : Item) (γ₀ γ₁ : E 1 → E 3) (γ₂ : E 2 → E 2) : PhaseCoords 4 :=
  Fin.cases (motive := fun i : Fin 3 => E (phaseDim i) → E (4-phaseDim i) → E 4)
    ((AxisPlanes.family z.D z.axis).chart γ₀)
    (Fin.cases (motive := fun j : Fin 2 => E (phaseDim j.succ) → E (4-phaseDim j.succ) → E 4)
      ((AxisPlanes.family (AxisPlanes.flip z.D) z.axis).chart γ₁)
      (Fin.cases (motive := fun j : Fin 1 => E (phaseDim j.succ.succ) →
        E (4-phaseDim j.succ.succ) → E 4) ((TwinPlanes.family z.D z.mixed).chart γ₂)
        (fun a => Fin.elim0 a)))

lemma classify (h : Bundle z d γ₀ γ₁ γ₂) (hi : Active true z.t z.B z.C i)
    (y : E (phaseDim i)) {v : E (4-phaseDim i)} (hv : ‖v‖ < d/2) :
    label z.D d (coords z γ₀ γ₁ γ₂ i y v) = i := by
  fin_cases i
  · have H := h.first hi
    unfold AxisBlock.Solved at H
    have hp := single z.D h.gaps y (Solution_bound H.solution hv y)
    unfold label
    exact (ite_eq_left hp.1).trans (ite_eq_right hp.2.not_gt)
  · have H := h.second hi
    unfold AxisBlock.Solved at H
    have hp := single (AxisPlanes.flip z.D) h.gaps y (Solution_bound H.solution hv y)
    exact ite_eq_right hp.2.not_gt
  · have H := h.mixed hi
    unfold TwinBlock.Solved at H
    have hp := both h.gaps y (Solution_bound H.solution hv y)
    unfold label
    exact (ite_eq_left hp.1).trans (ite_eq_left hp.2)

end Corner.PairAtlas
