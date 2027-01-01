module
public import Resonant.RadialPair.Grid

@[expose] public noncomputable section
namespace Corner.RadialPair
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

def rot : E 2 →L[ℝ] E 1 × E 1 :=
  ((Real.sqrt 2)⁻¹ • (grid.fst+grid.snd)).prod ((Real.sqrt 2)⁻¹ • (grid.fst-grid.snd))

lemma sum (α : E 2) : line (rot α).1 =
    (Real.sqrt 2)⁻¹ * (line (grid.fst α) + line (grid.snd α)) := by
  simp [rot,mul_add]

lemma diff (α : E 2) : line (rot α).2 =
    (Real.sqrt 2)⁻¹ * (line (grid.fst α) - line (grid.snd α)) := by
  simp [rot]

lemma norm (α : E 2) : ‖α‖^2 = ‖(rot α).1‖^2 + ‖(rot α).2‖^2 := by
  rw [grid.norm_sq α,length,length,length,length,sq_abs,sq_abs,sq_abs,sq_abs,
    sum,diff,mul_pow,mul_pow,inv_pow,Real.sq_sqrt (by norm_num)]
  ring

lemma bij : Function.Bijective rot := by
  have hi : Function.Injective rot := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hh := norm x
    simpa [hx] using hh
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := rot.toLinearMap) (by simp [E,Module.finrank_prod])).mp hi⟩

def diagonal : PairAxes.PairLines where
  split := (LinearEquiv.ofBijective rot.toLinearMap bij).toContinuousLinearEquiv
  norm := norm

lemma diag_sum (α : E 2) : line (diagonal.fst α) =
    (Real.sqrt 2)⁻¹ * (line (grid.fst α) + line (grid.snd α)) := sum α

lemma diag_diff (α : E 2) : line (diagonal.snd α) =
    (Real.sqrt 2)⁻¹ * (line (grid.fst α) - line (grid.snd α)) := diff α

end Corner.RadialPair
