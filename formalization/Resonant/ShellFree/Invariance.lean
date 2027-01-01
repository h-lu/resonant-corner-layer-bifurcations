module
public import Resonant.Shell.Geometry

@[expose] public noncomputable section
namespace Corner.ShellFree
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}

lemma mapped (g : E N ≃ₗᵢ[ℝ] E N) (hx : x ∈ (shell N).Ω) : g x ∈ (shell N).Ω := by
  change 1/2 < ‖g x‖ ∧ ‖g x‖ < 3/2
  rw [g.norm_map]
  exact hx

lemma lap_symmetry (g : E N ≃ₗᵢ[ℝ] E N)
    (hu : ∀ x ∈ (shell N).Ω, u (g x) = u x) (hx : x ∈ (shell N).Ω) :
    Lap u (g x) = Lap u x := by
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  have he : (u ∘ g) =ᶠ[𝓝 x] u :=
    (shell_open.eventually_mem hx).mono fun y hy => hu y hy
  have ht := g.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right u
    uniqueDiffOn_univ (x := x) (mem_univ _) 2
  rw [preimage_univ,iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at ht
  conv_lhs => rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (e.map g)]
  conv_rhs => rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (he.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]
  change _ = iteratedFDeriv ℝ 2 (u ∘ g.toContinuousLinearEquiv) x _
  rw [ht,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [OrthonormalBasis.map_apply]
  congr 1
  ext j
  fin_cases j <;> rfl

lemma no_radial (hN : 2 ≤ N)
    (hu : ∀ g : E N ≃ₗᵢ[ℝ] E N, (∀ x ∈ (shell N).Ω, u (g x) = u x) → ∀ x, g x = x)
    (y : E N) : ∃ x ∈ (shell N).Ω, ∃ z ∈ (shell N).Ω, dist x y = dist z y ∧ u x ≠ u z := by
  by_contra! h
  let K := Submodule.span ℝ ({y} : Set (E N))
  have hy : K.reflection y = y :=
    (Submodule.reflection_eq_self_iff _).mpr (Submodule.subset_span (mem_singleton y))
  have hs : ∀ x ∈ (shell N).Ω, u (K.reflection x) = u x := by
    intro x hx
    exact h _ (mapped K.reflection hx) x hx (by
        simpa only [hy] using K.reflection.isometry.dist_eq x y)
  have he : K = ⊤ := eq_top_iff.mpr fun x _ =>
    (Submodule.reflection_eq_self_iff _).mp (hu _ hs x)
  have hk : Module.finrank ℝ K ≤ 1 := by
    simpa using (finrank_span_le_card (R := ℝ) ({y} : Set (E N)))
  rw [he,finrank_top] at hk
  simp at hk
  omega

end Corner.ShellFree
