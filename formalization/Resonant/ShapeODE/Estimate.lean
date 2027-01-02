module
public import Resonant.ShapeODE.Slots

@[expose] public noncomputable section
namespace Corner.ShapeODE
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}

lemma split_bound (hf : Growing K m₀ F) (ho : IsOpen K) (hr : ρ ∈ K) (x s : ℝ) (j : ℕ) :
    ‖iteratedFDeriv ℝ (j+1) (joint F) (ρ,s,x)‖ ≤
    ‖one‖ * ‖iteratedFDeriv ℝ j (joint (shape F)) (ρ,s,x)‖ +
    ‖two‖ * ‖iteratedFDeriv ℝ j (joint (rd F 1)) (ρ,s,x)‖ +
    ‖three‖ * ‖iteratedFDeriv ℝ j (joint (tangent F)) (ρ,s,x)‖ := by
  have he : fderiv ℝ (joint F) =ᶠ[𝓝 (ρ,s,x)]
      one ∘ joint (shape F) + two ∘ joint (rd F 1) + three ∘ joint (tangent F) := by
    filter_upwards [continuousAt_fst.eventually (ho.mem_nhds hr)] with q hq
    exact split hf hq _ _
  have ha : ContDiffAt ℝ ∞ (joint (shape F)) (ρ,s,x) :=
    (hf.direction ho _).reorder hr x s
  have hb : ContDiffAt ℝ ∞ (joint (rd F 1)) (ρ,s,x) := (hf.normal 1).reorder hr x s
  have hc : ContDiffAt ℝ ∞ (joint (tangent F)) (ρ,s,x) := (hf.angle ho).reorder hr x s
  have h₁ := (one.contDiff (n := j)).contDiffAt.comp _ (ha.of_le (by simp))
  have h₂ := (two.contDiff (n := j)).contDiffAt.comp _ (hb.of_le (by simp))
  have h₃ := (three.contDiff (n := j)).contDiffAt.comp _ (hc.of_le (by simp))
  have h₁₂ : ContDiffAt ℝ j (one ∘ joint (shape F) + two ∘ joint (rd F 1)) (ρ,s,x) := h₁.add h₂
  rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_add_apply
    h₁₂ h₃,iteratedFDeriv_add_apply h₁ h₂]
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add
    (one.norm_iteratedFDeriv_comp_left ha (by simp))
    (two.norm_iteratedFDeriv_comp_left hb (by simp))))
    (three.norm_iteratedFDeriv_comp_left hc (by simp)))

lemma Growing.value {I : Set ℝ} (hf : Growing I j F) (hk : K ⊆ I) (hc : IsCompact K) :
    ∃ C > 0, ∀ ρ ∈ K, ∀ s x, |F (ρ,x) s| ≤ C*(1+|s|)^j := by
  have hs : K ×ˢ Icc 0 period ⊆ Sector I := prod_mono hk (subset_univ _)
  obtain ⟨C,hC,hb⟩ := hf.both.bound.weight hs (hc.prod isCompact_Icc)
  refine ⟨C,hC,fun ρ hr s x => ?_⟩
  obtain ⟨t,ht,he⟩ := ((hf.smooth_at s ρ (hk hr)).1.exists_mem_Ico Curve.period_pos x 0)
  rw [zero_add] at ht
  change F (ρ,x) s = F (ρ,t) s at he
  rw [he]
  simpa only [zpow_natCast] using hb (ρ,t) ⟨hr,Ico_subset_Icc_self ht⟩ s

theorem Growing.estimate {I : Set ℝ} (hf : Growing I j F) (ho : IsOpen I) (hk : K ⊆ I)
    (hc : IsCompact K) (i : ℕ) :
    ∃ C > 0, ∀ ρ ∈ K, ∀ s x, ‖iteratedFDeriv ℝ i (joint F) (ρ,s,x)‖ ≤ C*(1+|s|)^j := by
  induction i generalizing F with
  | zero => simpa only [norm_iteratedFDeriv_zero,joint,Real.norm_eq_abs] using hf.value hk hc
  | succ i ih =>
    obtain ⟨A,hA,h₁⟩ := ih (F := shape F) (hf.direction ho (1,0))
    obtain ⟨B,hB,h₂⟩ := ih ((hf.normal 1).mono (by omega))
    obtain ⟨C,hC,h₃⟩ := ih (hf.angle ho)
    let D := ‖one‖*A + ‖two‖*B + ‖three‖*C
    refine ⟨D+1,by unfold D; positivity,fun ρ hr s x => ?_⟩
    refine (split_bound hf ho (hk hr) x s i).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one :
      D ≤ D+1) (by positivity))
    unfold D
    rw [add_mul,add_mul,mul_assoc,mul_assoc,mul_assoc]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (h₁ ρ hr s x) (norm_nonneg one))
      (mul_le_mul_of_nonneg_left (h₂ ρ hr s x) (norm_nonneg two)))
      (mul_le_mul_of_nonneg_left (h₃ ρ hr s x) (norm_nonneg three))

end Corner.ShapeODE
