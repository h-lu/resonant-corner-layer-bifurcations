module
public import Resonant.WindowArea.Change

@[expose] public noncomputable section
namespace Corner.WindowArea
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {Y : Cylinder} {L : Levels} {ψ : Traveling}
    {N k n m j i M : ℕ} {a b c r s t C A B H p θ ε δ ρ η h x y D : ℝ}
    {d : Data N} {U : Family N} {f : Field N} {σ : Bool}
open Centers MeanWindow SingularPatch
open scoped ENNReal
open WindowGap
variable {ι X : Type} {I : Set ℝ} {V : ι → Set ℝ} {R : ℝ} {z : ℕ → ℕ → ℝ}
open WindowSum
variable {S : Scheme v Y L p} {T C₀ : ℝ} {gen : Bool} {K : Set ℝ}
open WindowRate
open scoped Real
variable {q : ℝ × ℝ → ℝ≥0∞} {w : ℝ≥0∞}
variable {d₃ : Data 3} {U₃ : Family 3} {f₃ : Field 3}
    {d₂ : Data 2} {U₂ : Family 2} {f₂ : Field 2}
variable {K₀ : Set (E N)} {g : Field N} {P : Revolution} {G : Placement}

lemma Change.constant {g₂ : Field 2} (chg : Change d₂ g₂) (hd : Geometry d₂) (v : Normal) :
    curveConstant v (d₂.perturb g₂) = curveConstant v d₂ := by
  rw [curveConstant,curveConstant,chg.surface]
  congr 1
  apply setIntegral_congr_fun
  · exact hd.surface_compact.measurableSet
  intro x hx
  simp [alpha,chg.kappa hx]

lemma Change.jets {g₃ : Field 3} (chg : Change d₃ g₃)
    (hs : d₃.surface = Corner.torus P ρ G)
    (hr : Realizes P ρ G d₃.q (Lap d₃.p)) :
    Realizes P ρ G (d₃.perturb g₃).q (Lap (d₃.perturb g₃).p) := by
  intro i t φ
  have ha : G (revPoint P ρ t φ 0) ∈ d₃.surface := by
    rw [hs]
    exact ⟨t,φ,rfl⟩
  have hc : ContinuousAt (fun r => G (revPoint P ρ t φ r)) 0 := by
    apply G.continuous.continuousAt.comp
    unfold revPoint
    fun_prop
  have he := (chg.near _ ha).comp_tendsto hc.tendsto
  exact ⟨(he.iteratedDeriv_eq i).trans (hr i t φ).1,(hr i t φ).2⟩

lemma collect (hd : Geometry d) (h₁ : LowerBound d a)
    (h₂ : ∀ g, Change d g → Geometry (d.perturb g) →
      SimpleFolds (d.perturb g) → LowerBound (d.perturb g) b) : SingularCounts d a b := by
  refine ⟨h₁,fun K hK => ?_⟩
  obtain ⟨O,hO,ho⟩ := genericOffInterface d hd K hK
  refine ⟨O,hO,fun g hg he => ?_⟩
  have h := changes hd hK hg
  exact ⟨ho g hg he,h₂ g h (h.geometry hd) (ho g hg he)⟩

end Corner.WindowArea
