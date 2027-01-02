module
public import Resonant.TwinBlock.Cover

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

def label (D : PairAxes.Two) (d : ℝ) (x : E 4) : Fin 3 :=
  if d < ‖D.fst x‖ then (if d < ‖D.snd x‖ then 2 else 0) else 1

lemma large (hR : d*4 < R) (θ : E 1) (hv : ‖ξ₀‖ < d) :
    d < ‖(CircleNormal.circle R).point θ ξ₀‖ := by
  have hd : 0 < d := (norm_nonneg _).trans_lt hv
  have hp := CircleNormal.positive_offset (hv.trans (by linarith : d < R))
  rw [CircleNormal.formula,norm_smul,norm_dir,mul_one,Real.norm_of_nonneg hp.le]
  rw [CircleFrame.length,abs_lt] at hv
  linarith [hv.1]

lemma single (D : PairAxes.Two) (h : Gaps z d) (θ : E 1) (hv : ‖v‖ < d) :
    d < ‖D.fst ((AxisPlanes.family D z.axis).point θ v)‖ ∧
    ‖D.snd ((AxisPlanes.family D z.axis).point θ v)‖ < d := by
  rw [AxisPlanes.point,D.left,D.right]
  exact ⟨large h.axis θ ((AxisPlanes.plane3.bound₁ v).trans_lt hv),
    (AxisPlanes.plane3.bound₂ v).trans_lt hv⟩

lemma both (h : Gaps z d) (α : E 2) (hv : ‖σ‖ < d) :
    d < ‖z.D.fst ((TwinPlanes.family z.D z.mixed).point α σ)‖ ∧
    d < ‖z.D.snd ((TwinPlanes.family z.D z.mixed).point α σ)‖ := by
  rw [TwinPlanes.point,z.D.left,z.D.right]
  exact ⟨large h.mixed _ ((grid.bound₁ σ).trans_lt hv),
    large h.mixed _ ((grid.bound₂ σ).trans_lt hv)⟩

lemma away (D : PairAxes.Two) (h : Gaps z d) (hξ : ‖ξ‖ < d/4) (θ : E 1) (hv : ‖v‖ < d) :
    (AxisPlanes.family D z.axis).point θ v ≠ ξ := by
  intro he
  have hg := (single D h θ hv).1
  rw [he] at hg
  linarith [D.bound₁ ξ,h.width]

lemma distant (h : Gaps z d) (hξ : ‖ξ‖ < d/4) (α : E 2) (hv : ‖σ‖ < d) :
    (TwinPlanes.family z.D z.mixed).point α σ ≠ ξ := by
  intro he
  have hg := (both h α hv).1
  rw [he] at hg
  linarith [z.D.bound₁ ξ,h.width]

end Corner.PairAtlas
