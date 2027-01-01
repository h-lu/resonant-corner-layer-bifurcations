module
public import Resonant.ShellPerturb.Uniform

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}
open Shell ShellInvariant ShellLevels RadialGround SeedEstimate
variable {χ η f g : Line} {I : ℝ} {D : Built v (0 : Field N) R} {H : Built v (seed N k I χ) U}
  {hd : Geometry ((shell N).mean p)} {hN : 2 ≤ N}
open Angular Harmonic ShellRadial
variable {S : System N h (R h) f δ} {Y W : Field N}
variable {γ ρ τ ξ β : ℝ}

variable {e₀ : E N ≃ₗᵢ[ℝ] E N}


lemma lap_comp (g : E N ≃ₗᵢ[ℝ] E N) (u : Field N) (x : E N) :
    Lap u (g x) = Lap (u ∘ g) x := by
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  have ht := g.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right u
    uniqueDiffOn_univ (x := x) (mem_univ _) 2
  rw [preimage_univ,iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at ht
  conv_lhs => rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (e.map g)]
  conv_rhs => rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = iteratedFDeriv ℝ 2 (u ∘ g.toContinuousLinearEquiv) x _
  rw [ht,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [OrthonormalBasis.map_apply]
  congr 1
  ext j
  fin_cases j <;> rfl


lemma pairing_comp (g : E N ≃ₗᵢ[ℝ] E N) (u w : Field N) :
    Pairing (shell N) (u ∘ g) (w ∘ g) = Pairing (shell N) u w := by
  have hm := g.measurePreserving.restrict_preimage shell_open.measurableSet
  have he : g ⁻¹' (shell N).Ω = (shell N).Ω := by
    ext x
    exact ⟨fun hx => by simpa using inside_map g.symm (show g x ∈ (shell N).Ω from hx),fun hx => inside_map g hx⟩
  rw [he] at hm
  exact hm.integral_comp g.toHomeomorph.measurableEmbedding (fun y => u y * w y)

lemma classical_comp (hN : 2 ≤ N) (g : E N ≃ₗᵢ[ℝ] E N)
    (hu : ClassicalField (shell N) u) : ClassicalField (shell N) (u ∘ g) := by
  refine ⟨fun x hx => (hu.1 _ (closed_map g hx)).comp x g.contDiff.contDiffAt,?_⟩
  intro x hx v hv
  change fderiv ℝ (u ∘ g.toContinuousLinearEquiv) x v = 0
  rw [g.toContinuousLinearEquiv.comp_right_fderiv]
  change fderiv ℝ u (g x) (g v) = 0
  have h₁ := RefBuild.inward_eq (geometry hN) hx hv
  have hy := frontier_map g hx
  apply hu.2 _ hy
  rcases boundary hx with hi|hi
  · rw [neg_injective (h₁.symm.trans (RefBuild.inward_eq (geometry hN) hx (inner_normal hx hi))),
      map_neg,← direction_map]
    exact inner_normal hy ((g.norm_map _).trans hi)
  rw [neg_injective (h₁.symm.trans (RefBuild.inward_eq (geometry hN) hx (outer_normal hx hi))),
    ← direction_map]
  exact outer_normal hy ((g.norm_map _).trans hi)


end Corner.ShellPerturb
