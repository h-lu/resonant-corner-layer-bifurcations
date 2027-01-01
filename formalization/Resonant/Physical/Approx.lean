module
public import Resonant.Physical.Expansion

/-! Finite initial-segment approximants in the exact c b⁻² integral. -/
public noncomputable section
namespace Corner.Physical.Expansion
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {b : Field N} {U : Family N} {h l : ℝ} {c : Line}
  {s : Setup d U h b c} (A : Expansion s) {e : ℕ → Field N}

lemma ae_sum {n : ℕ} (u : Fin n → H d) (f : Fin n → Field N)
    (hu : ∀ i, ⇑(u i) =ᵐ[volume.restrict d.Ω] f i) (a : Fin n → ℝ) :
    ⇑(∑ i, a i • u i) =ᵐ[volume.restrict d.Ω] ∑ i, a i • f i := by
  refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ => ?_)
  exact (Lp.coeFn_smul (a i) (u i)).trans ((hu i).fun_comp (a i • ·))

lemma approx (he : ∀ i, Represents (A.vec i) (fieldJet (e i))) (f : Field N)
    (hf : MemLp f 2 (volume.restrict d.Ω)) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ a : Fin n → ℝ,
      let w := f - ∑ i, a i • e i.val
      weighted d b c h w w < ε^2 := by
  let F := hf.toLp f
  let x := s.M F
  let a := fun i => A.basis.repr x i
  obtain ⟨n,hn⟩ := ((A.basis.hasSum_repr x).tendsto_sum_nat.eventually
    (Metric.ball_mem_nhds x hε)).exists
  refine ⟨n,fun i => a i.val,?_⟩
  let W := F - ∑ i : Fin n, a i.val • J s.geom (A.vec i.val)
  have hW : ⇑W =ᵐ[volume.restrict d.Ω] f - ∑ i : Fin n, a i.val • e i.val := by
    refine (Lp.coeFn_sub F _).trans (hf.coeFn_toLp.sub (ae_sum _ _ (fun i => ?_) _))
    rw [J_val]
    exact (he _).1
  change weighted _ _ _ _ _ _ < _
  rw [← s.mass hW hW,real_inner_self_eq_norm_sq]
  have hEq : s.M W = x - ∑ i ∈ Finset.range n, a i • A.basis i := by
    unfold W
    rw [map_sub,map_sum,← Fin.sum_univ_eq_sum_range]
    apply congrArg (x - ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,← A.image]
    rfl
  rw [hEq,← dist_eq_norm,dist_comm]
  exact pow_lt_pow_left₀ hn dist_nonneg (by decide : 2 ≠ (0:ℕ))

lemma ortho_fields (he : ∀ i, Represents (A.vec i) (fieldJet (e i))) :
    ∀ i j, i ≠ j → weighted d b c h (e i) (e j) = 0 := by
  intro i j hij
  exact (s.K_mass (he i) (he j)).symm.trans (A.ortho.2 hij)

end Corner.Physical.Expansion
