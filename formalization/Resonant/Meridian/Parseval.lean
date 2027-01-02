module
public import Resonant.Meridian.Density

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


section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
lemma sq_sum (e : HilbertBasis ι ℂ E) (w : E) :
    HasSum (fun i => ‖⟪e i,w⟫_ℂ‖^2) (‖w‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_ofNat,HilbertBasis.repr_apply_apply,
    LinearIsometryEquiv.norm_map] using lp.hasSum_norm (by norm_num) (e.repr w)

lemma orthogonal_sum (e : ι → E) (hn : ∀ i, ‖e i‖ ≠ 0)
    (ho : ∀ i j, i ≠ j → ⟪e i,e j⟫_ℂ = 0) (ht : ∀ w, (∀ i, ⟪e i,w⟫_ℂ = 0) → w = 0) (w : E) :
    HasSum (fun i => ‖⟪e i,w⟫_ℂ‖^2 / ‖e i‖^2) (‖w‖^2) := by
  let f (i : ι) := (‖e i‖:ℂ)⁻¹ • e i
  have hf : Orthonormal ℂ f := by
    constructor
    · intro i
      simp [f,norm_smul,hn]
    · intro i j h
      simp only [f,inner_smul_left,inner_smul_right,ho i j h,mul_zero]
  have hc : (Submodule.span ℂ (range f))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    rw [Submodule.mem_bot]
    apply ht
    intro i
    have he := (Submodule.mem_orthogonal _ _).mp hu (f i)
      (Submodule.subset_span (mem_range_self _))
    simpa [f,inner_smul_left,hn] using he
  have hs := sq_sum (HilbertBasis.mkOfOrthogonalEqBot hf hc) w
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot] at hs
  simpa only [f,inner_smul_left,map_inv₀,Complex.conj_ofReal,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_norm,mul_pow,inv_pow,div_eq_inv_mul] using hs

end

lemma parseval (L : Ladder) (y : H) :
    HasSum (fun q => ‖⟪vector L q,y⟫_ℂ‖^2 / period) (‖y‖^2) := by
  have hn (q : Index) : ‖vector L q‖ ≠ 0 := fun h => positive.ne' (by rw [← vector_norm L q,h]; simp)
  have ht := orthogonal_sum (vector L) hn (fun q r h => by rw [vector_inner]; simp [h])
    (fun _ => total L) y
  simpa only [vector_norm] using ht

lemma energy_sum (S : Scale) (u : graph S.A) :
    HasSum (fun q => level S q * (‖⟪vector S.L q,J S.A u⟫_ℂ‖^2 / period)) (‖u‖^2) := by
  have hn (q : Index) : ‖mode S q‖ ≠ 0 := by
    have h := mul_pos (zero_lt_one.trans_le (level_ge S q)) positive
    rw [← mode_norm] at h
    exact fun he => by simp [he] at h
  have ht := orthogonal_sum (mode S) hn (fun q r h => by rw [mode_inner]; simp [h])
    (fun _ => mode_total S) u
  apply ht.congr
  intro P
  apply Finset.sum_congr rfl
  intro q _
  dsimp only
  have hp := zero_lt_one.trans_le (level_ge S q)
  have he := positive
  rw [diagonal,mode_norm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  field_simp


end Corner.Meridian
