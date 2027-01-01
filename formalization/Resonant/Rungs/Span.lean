module
public import Resonant.Rungs.Series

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


def spanAt (S : Scale) (F : Fin k → Meridian.Index) :=
  Submodule.span ℂ (range fun j => (Real.sqrt period:ℂ)⁻¹ • mode S (F j))

lemma dim {F : Fin k → Meridian.Index} (hF : Function.Injective F) :
    Module.finrank ℂ (spanAt S F) = k := by
  have he : LinearIndependent ℂ (fun j => (Real.sqrt period:ℂ)⁻¹ • mode S (F j)) := by
    apply LinearIndependent.of_comp (J S.A).toLinearMap
    simpa only [Function.comp_def,ContinuousLinearMap.coe_coe,map_smul,J_mode] using
      (normalized_vectors S.L).linearIndependent.comp _ hF
  exact (finrank_span_eq_card he).trans (Fintype.card_fin _)

lemma span_upper {F : Fin k → Meridian.Index}
    (he : ∀ j, symbol S M h (F j) ≤ a) (hu : u ∈ spanAt S F) :
    energy (central S M h) u ≤ a * Rayleigh.mass u := by
  apply upper_bound
  intro q hq
  have hn (j) : q ≠ F j := fun heq => hq.not_ge (heq.symm ▸ he j)
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
  simp only [map_sum,map_smul,J_mode,inner_sum,inner_smul_right,vector_inner,
    ite_eq_right (hn _),mul_zero,Finset.sum_const_zero]

lemma avoid (F : Fin k → Meridian.Index) (hW : k < Module.finrank ℂ W) :
    ∃ u ∈ W, u ≠ 0 ∧ ∀ j, ⟪vector S.L (F j),J S.A u⟫_ℂ = 0 := by
  have : FiniteDimensional ℂ W := Module.finite_of_finrank_pos (by omega)
  let f : W →ₗ[ℂ] Fin k → ℂ :=
    LinearMap.pi fun j =>
      ((innerSL ℂ (vector S.L (F j))).toLinearMap.comp (J S.A).toLinearMap).comp W.subtype
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by rw [Module.finrank_fin_fun]; exact hW))
  exact ⟨x,x.2,fun h => hx0 (Subtype.ext h),fun j => congrFun (LinearMap.mem_ker.mp hx) j⟩

lemma cross_upper (R : Resolution P) {F : Fin k → Meridian.Index}
    (hi : Function.Injective F) (hn : n < k)
    (he : ∀ j, symbol S M h (F j) ≤ a) :
    ∃ u, u ≠ 0 ∧ R.val n * Rayleigh.mass u ≤ energy P.T u ∧
      energy (central S M h) u ≤ a * Rayleigh.mass u := by
  obtain ⟨u,hu,hz,h₀⟩ := exists_lower R (W := spanAt S F) (by rw [dim hi]; exact hn)
  exact ⟨u,hz,h₀,span_upper he hu⟩

lemma cross_lower (R : Resolution P) {F : Fin k → Meridian.Index}
    (hn : k ≤ n) (he : ∀ q, symbol S M h q < a → q ∈ range F) :
    ∃ u, u ≠ 0 ∧ a * Rayleigh.mass u ≤ energy (central S M h) u ∧
      energy P.T u ≤ R.val n * Rayleigh.mass u := by
  obtain ⟨u,hu,hz,ho⟩ := avoid F (W := initial R n) (by rw [initial_rank]; omega)
  refine ⟨u,hz,lower_bound _ _ _ ?_,initial_upper R hu⟩
  intro q hq
  obtain ⟨j,rfl⟩ := he q hq
  exact ho j


end Corner.Rungs
