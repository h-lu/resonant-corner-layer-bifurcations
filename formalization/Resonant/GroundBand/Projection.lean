module
public import Resonant.Rungs.Coarse

@[expose] public noncomputable section
namespace Corner.GroundBand
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T U : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}

def first (S : Scale) := Submodule.span ℂ (Set.range fun i : ℤ => mode S (0,i))

lemma mem {i : ℤ} : mode S (0,i) ∈ first S :=
  Submodule.subset_span (mem_range_self _)

lemma span (hu : u ∈ spanAt S (band N)) : u ∈ first S :=
  (Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact (first S).smul_mem _ mem) : spanAt S (band N) ≤ first S) hu

def cut (S : Scale) (N : ℕ) (u : graph S.A) :=
  ∑ i, projectionCoeff S (band N i) u • mode S (band N i)

lemma cut_mem (S : Scale) (N : ℕ) (u : graph S.A) : cut S N u ∈ first S :=
  (first S).sum_mem fun _ _ => (first S).smul_mem _ mem

lemma coeff (S : Scale) (N : ℕ) (u : graph S.A) (q : Meridian.Index) :
    ⟪vector S.L q,J S.A (cut S N u)⟫_ℂ =
      if q ∈ range (band N) then ⟪vector S.L q,J S.A u⟫_ℂ else 0 := by
  simp only [cut,map_sum,map_smul,J_mode,inner_sum,inner_smul_right,vector_inner]
  split_ifs with h
  · obtain ⟨j,rfl⟩ := h
    rw [Finset.sum_eq_single j]
    · simp only [ite_true,projectionCoeff]
      exact div_mul_cancel₀ _ (by exact_mod_cast Meridian.positive.ne')
    · intro i _ hi
      rw [ite_eq_right (mt (distinct N).eq_iff.mp (Ne.symm hi)),mul_zero]
    simp
  exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (fun hq => h ⟨i,hq.symm⟩),mul_zero]

lemma omit_coeff (u : graph S.A) (hq : q ∈ range (band N)) :
    ⟪vector S.L q,J S.A (u - cut S N u)⟫_ℂ = 0 := by
  rw [map_sub,inner_sub_right,coeff,ite_eq_left hq,sub_self]

def Split (S : Scale) (M : Cylinder) (h γ : ℝ) (f w : graph S.A) :=
  f ∈ first S ∧
  (∀ q, ⟪vector S.L q,J S.A f⟫_ℂ = 0 ∨ ⟪vector S.L q,J S.A w⟫_ℂ = 0) ∧
  γ * Rayleigh.mass w ≤ energy (central S M h) w

lemma large (hh : 0 < h) (hρ : 0 < M.ρ) (v : Normal) (γ : ℝ) :
    ∃ N, γ ≤ bulk v M h N := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.sqrt (γ+v.a)/(h*M.ρ))
  have he := (div_lt_iff₀ (mul_pos hh hρ)).mp hN
  rw [mul_comm] at he
  refine ⟨N,?_⟩
  unfold bulk meridianK
  by_cases h₀ : 0 ≤ γ+v.a
  · nlinarith [Real.sq_sqrt h₀,Real.sqrt_nonneg (γ+v.a)]
  linarith [sq_nonneg (h*M.ρ*N)]

lemma split (G : Ground v S γ) (hd : Valid M h) (u : graph S.A) :
    ∃ f w, u = f + w ∧ Split S M h γ f w := by
  obtain ⟨N,hN⟩ := large hd.hp hd.rho v γ
  refine ⟨cut S N u,u - cut S N u,(add_sub_cancel ..).symm,cut_mem _ _ _,fun q => ?_,
    lower_bound M h _ ?_⟩
  · by_cases hq : q ∈ range (band N)
    · exact Or.inr (omit_coeff _ hq)
    exact Or.inl (by rw [coeff,ite_eq_right hq])
  intro q hq
  obtain ⟨h₁,h₂⟩ := G.small (lt_min hq (hq.trans_le hN))
  exact omit_coeff _ (includes _ h₁ h₂.le)

end Corner.GroundBand
