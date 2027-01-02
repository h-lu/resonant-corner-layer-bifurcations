module
public import Resonant.Folds.Resolver

/-! Compactness on C(Ω̄) via Banach-Steinhaus on difference
quotients and Arzelà-Ascoli. No subcritical dimension bound enters. -/
@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}

def quotient (B : Base N) (z : B.d.closed × B.d.closed) : X B →L[ℝ] ℝ :=
  (dist z.1 z.2)⁻¹ • ((ContinuousMap.evalCLM (M := ℝ) ℝ z.1 -
    ContinuousMap.evalCLM (M := ℝ) ℝ z.2).comp (S B))

lemma quotient_eq (u : X B) (x y : B.d.closed) :
    ‖quotient B (x,y) u‖ = dist (S B u x) (S B u y) / dist x y := by
  change ‖(dist x y)⁻¹ • (S B u x - S B u y)‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr dist_nonneg),
    ← dist_eq_norm,div_eq_mul_inv,mul_comm]

lemma quotient_bound (u : X B) : ∃ L : ℝ, ∀ z, ‖quotient B z u‖ ≤ L := by
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact B.ok.compact
    (rep_smooth u).locallyLipschitz.locallyLipschitzOn
  refine ⟨L,?_⟩
  rintro ⟨x,y⟩
  rw [quotient_eq]
  by_cases he : x = y
  · simp [he]
  · rw [div_le_iff₀ (dist_pos.mpr he)]
    exact hL.dist_le_mul x x.2 y y.2

lemma S_lipschitz (B : Base N) : ∃ K : ℝ≥0, ∀ u ∈ closedBall (0 : X B) 1,
    LipschitzWith K (S B u) := by
  obtain ⟨K,hK⟩ := banach_steinhaus (g := quotient B) quotient_bound
  refine ⟨⟨max K 0,le_max_right ..⟩,?_⟩
  intro u hu
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases he : x = y
  · simp [he]
  have hb : ‖quotient B (x,y) u‖ ≤ K :=
    ((quotient B (x,y)).le_opNorm u).trans
      ((mul_le_of_le_one_right (norm_nonneg _)
        (by simpa [mem_closedBall] using hu)).trans (hK _))
  rw [quotient_eq,div_le_iff₀ (dist_pos.mpr he)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)

lemma S_compact (B : Base N) : IsCompactOperator (S B) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall (S B).toLinearMap one_pos).mpr ?_
  let s := (S B) '' closedBall (0 : X B) 1
  obtain ⟨K,hK⟩ := S_lipschitz B
  have he : Equicontinuous (fun u : s => (u.val : B.d.closed → ℝ)) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ K
    rintro ⟨_,u,hu,rfl⟩
    exact hK u hu
  have : T2Space (UniformOnFun (↥B.d.closed) ℝ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (𝔖 := {K : Set B.d.closed | IsCompact K}) (F := fun u : X B => (u : B.d.closed → ℝ))
    (s := s) (fun _ h => h) (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding)
    (fun K _ => he.equicontinuousOn K) ?_
  intro K hK x hx
  refine ⟨closedBall (0:ℝ) 1,isCompact_closedBall ..,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  exact ((S B u).norm_coe_le_norm _).trans ((S_bound u).trans (by simpa [mem_closedBall] using hu))

end Corner.Folds
