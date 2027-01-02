module
public import Resonant.Meridian.Cutoff

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}
variable {S : Scale} {A : Weight}
variable {u₀ u₁ : graph A} {v₀ v₁ : graph S.A}


lemma cut_norm (S : Scale) (hε : 0 < ε) :
    ‖J S.A - truncation S (ε^2)⁻¹‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε.le
  intro u
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (inv_mul_le_iff₀ (sq_pos_of_pos hε)).mp (trunc_error S _ _)

theorem compact (S : Scale) : IsCompactOperator (J S.A) := by
  have hc : IsClosed {f : graph S.A →L[ℂ] H | IsCompactOperator f} :=
    isClosed_setOfPred_isCompactOperator
  change J S.A ∈ {f : graph S.A →L[ℂ] H | IsCompactOperator f}
  rw [← hc.closure_eq]
  refine (Metric.mem_closure_iff (a := J S.A) (s := {f : graph S.A →L[ℂ] H | IsCompactOperator f})).mpr ?_
  intro ε hε
  refine ⟨_,finite_compact S ((ε/2)^2)⁻¹,?_⟩
  exact (dist_eq_norm (J S.A) (truncation S ((ε/2)^2)⁻¹)).trans_lt <| (cut_norm S (half_pos hε)).trans_lt (half_lt_self hε)

lemma Rep.normalized (hf : Rep y f) : waveNorm f = ‖y‖ / Real.sqrt period := by
  rw [eq_div_iff (Real.sqrt_pos.2 positive).ne',mul_comm]
  have h := congrArg Real.sqrt hf.norm_sq
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul positive.le,
    Real.sqrt_sq (show 0 ≤ waveNorm f from Real.sqrt_nonneg _)] at h
  exact h.symm

lemma seq (S : Scale) (u : ℕ → WaveJet)
    (hu : ∀ i, WaveDomain (u i) ∧ jetDistSq (u i) zeroJet ≤ 1) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ w, WaveL2 w ∧
      Tendsto (fun i => waveNorm ((u (σ i)).val - w)) atTop (𝓝 0) := by
  let v (i : ℕ) := realize S (hu i).1
  have hr (i : ℕ) : Represents (v i) (u i) := represent S _
  obtain ⟨C,hC,h⟩ := upper_jet S
  have hp := positive
  have hb (i : ℕ) : v i ∈ Metric.closedBall 0 (Real.sqrt (C*period)) := by
    have hh := h (hr i) (Represents.zero _)
    rw [sub_zero] at hh
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le (hh.trans (mul_le_of_le_one_right
      (mul_nonneg (by linarith) hp.le) (hu i).2))
  have hc := IsCompactOperator.isCompact_closure_image_closedBall
    (f := (J S.A).toLinearMap) (compact S) (Real.sqrt (C*period))
  obtain ⟨y,_,σ,hσ,ht⟩ := hc.tendsto_subseq (x := fun i => J S.A (v i))
    (fun i => subset_closure (mem_image_of_mem _ (hb i)))
  refine ⟨σ,hσ,view y,(Rep.view _).mem,?_⟩
  have hh := (tendsto_iff_norm_sub_tendsto_zero.mp ht).div_const (Real.sqrt period)
  rw [zero_div] at hh
  exact hh.congr fun i => ((hr (σ i)).val.sub (Rep.view y)).normalized.symm

theorem core_of_scale (S : Scale) : MeridianCore :=
  ⟨fun _ => domain,fun _ h _ => density S h,seq S⟩

theorem core : MeridianCore := by
  obtain ⟨v,hv⟩ := normalProfiles
  obtain ⟨S,_⟩ := scale hv.1.1
  exact core_of_scale S


end Corner.Meridian
