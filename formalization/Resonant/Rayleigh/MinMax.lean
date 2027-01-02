module
public import Resonant.Rayleigh.Bounds

@[expose] public noncomputable section
namespace Corner.Rayleigh
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}

def initial (R : Resolution P) (n : ℕ) :=
  Submodule.span ℂ (range fun i : Fin (n+1) => R.vec i)

lemma initial_rank (R : Resolution P) (n : ℕ) :
    Module.finrank ℂ (initial R n) = n+1 := by
  have h : LinearIndependent ℂ (fun i : Fin (n+1) => R.vec i) := by
    apply LinearIndependent.of_comp (J S.A).toLinearMap
    simpa only [Function.comp_def,ContinuousLinearMap.coe_coe,R.image] using
      R.basis.orthonormal.linearIndependent.comp _ (Fin.val_injective (n := n+1))
  exact (finrank_span_eq_card h).trans (Fintype.card_fin _)

lemma initial_upper (R : Resolution P) (hu : u ∈ initial R n) :
    energy P.T u ≤ R.val n * mass u := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
  let d : ℕ → ℂ := fun i => if hi : i < n+1 then c ⟨i,hi⟩ else 0
  have he : ∑ i : Fin (n+1), c i • R.vec i = synth R (Finset.range (n+1)) d := by
    rw [synth,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp only [d,dite_eq_left i.isLt]
  rw [he]
  exact upper R _ _ fun _ hj => R.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

variable {W : Submodule ℂ (graph S.A)}

lemma avoid (R : Resolution P) (hW : n+1 ≤ Module.finrank ℂ W) :
    ∃ u ∈ W, u ≠ 0 ∧ ∀ j < n, ⟪R.basis j,J S.A u⟫_ℂ = 0 := by
  have : FiniteDimensional ℂ W := Module.finite_of_finrank_pos (by omega)
  let f : W →ₗ[ℂ] Fin n → ℂ :=
    LinearMap.pi fun j => ((innerSL ℂ (R.basis j)).toLinearMap.comp (J S.A).toLinearMap).comp W.subtype
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by rw [Module.finrank_fin_fun]; omega))
  refine ⟨x,x.2,fun h => hx0 (Subtype.ext h),fun j hj => ?_⟩
  exact congrFun (LinearMap.mem_ker.mp hx) ⟨j,hj⟩

lemma exists_lower (R : Resolution P) (hW : n+1 ≤ Module.finrank ℂ W) :
    ∃ u ∈ W, u ≠ 0 ∧ R.val n * mass u ≤ energy P.T u := by
  obtain ⟨u,hu,hne,h⟩ := avoid R hW
  exact ⟨u,hu,hne,lower R u fun j hj => h j (lt_of_not_ge fun hg => hj.not_ge (R.mono hg))⟩

theorem minmax (R : Resolution P) (n : ℕ) :
    IsLeast {a : ℝ | ∃ W : Submodule ℂ (graph S.A), n+1 ≤ Module.finrank ℂ W ∧
      ∀ u ∈ W, energy P.T u ≤ a * mass u} (R.val n) := by
  refine ⟨⟨initial R n,(initial_rank R n).ge,fun _ => initial_upper R⟩,?_⟩
  rintro a ⟨W,hw,he⟩
  obtain ⟨u,hu,hne,h⟩ := exists_lower R hw
  exact le_of_mul_le_mul_right (h.trans (he u hu)) (mass_pos hne)

lemma cross (R : Resolution P) (D : Resolution Q) (n : ℕ) :
    ∃ u, u ≠ 0 ∧ D.val n * mass u ≤ energy Q.T u ∧ energy P.T u ≤ R.val n * mass u := by
  obtain ⟨u,hu,hne,h⟩ := exists_lower D (initial_rank R n).ge
  exact ⟨u,hne,h,initial_upper R hu⟩

end Corner.Rayleigh
