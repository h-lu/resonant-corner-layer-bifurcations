module
public import Resonant.FibreJet.Taylor

@[expose] public noncomputable section
namespace Corner.FibreJet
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
open ShapeODE
variable {E₀ E₁ E₂ : Plane → ℝ → Line} {A : ℝ → Line} {I : Set ℝ} {S : ℕ → Profile}
open ShapeTaylor
open ShapeMetric (second radial_second)
open ShapeDefect (trunc_congr base_eq drs dxs Prefix qterm pterm q_order p_order)
open FibreShape (height Positive radial_height)
variable {l : ℕ}
variable {L : Drift P}

lemma small (D : ShapeSlide.Domain I K) (hf : Radial I F) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, ∀ x t, |t| ≤ Real.sqrt h →
      |h^2 * ShapeLimit.poly (F (ρ,x)) (2*n) t - h^2 * F (ρ,x) t| ≤ h^(n+1) := by
  obtain ⟨C,hC,he⟩ := ShapeSlide.uniform D (hf.derivatives (2*n+1))
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp (he.and (uniform D hf (2*n+1)))
  let B := C / (2*n+1).factorial
  have ht : Tendsto (fun h => Real.sqrt h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ShapeLimit.down.sqrt
  have hb : Tendsto (fun h => h*B) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ShapeLimit.down.mul_const B
  filter_upwards [ht.eventually (gt_mem_nhds hδ),ht.eventually (ge_mem_nhds zero_lt_one),
    hb.eventually (ge_mem_nhds zero_lt_one),self_mem_nhdsWithin] with h hh h₁ h₂ hp ρ hr x t h₃
  have hp' : 0 < h := hp
  have ht' (r) (hr : r ∈ uIcc 0 t) : r ∈ Metric.ball (0:ℝ) δ := by
    rw [mem_ball,Real.dist_eq,sub_zero]
    apply lt_of_le_of_lt _ (h₃.trans_lt hh)
    exact abs_le.mpr (uIcc_subset_Icc (abs_le.mp (by simp)) (abs_le.mp le_rfl) hr)
  have he' := scalar (n := 2*n) (t := t) (f := F (ρ,x))
    (fun r h => (hu (ht' r h)).2 _ hr x)
    (C := C) (fun r h => ((hu (ht' r h)).1 _ hr x).2)
  have ht'' : |t|^(2*n+1) ≤ h^n := by
    apply (pow_le_pow_left₀ (abs_nonneg _) h₃ _).trans
    rw [pow_succ,pow_mul,Real.sq_sqrt hp'.le]
    exact mul_le_of_le_one_right (by positivity) h₁
  rw [← mul_sub,abs_mul,abs_of_pos (sq_pos_of_pos hp'),abs_sub_comm]
  calc
    _ ≤ h^2 * (B * h^n) :=
      mul_le_mul_of_nonneg_left (he'.trans (mul_le_mul_of_nonneg_left ht''
        (by positivity))) (by positivity)
    _ = h^(n+1) * (h*B) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h₂

lemma truncation (D : ShapeSlide.Domain I K) (hf : Radial I F) (S : ℕ → Profile) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, ∀ x s, |h*s| ≤ Real.sqrt h →
      |trunc (2*(n+1)+1) (corrected S F) (ρ,x) s h -
        (trunc (2*(n+1)+1) S (ρ,x) s h + h^2 * F (ρ,x) (h*s))| ≤ h^(n+1) := by
  filter_upwards [small D hf n] with h he ρ hr x s hs
  rw [show 2*(n+1)+1 = 2*n+3 by omega,shift_trunc,add_sub_add_left_eq_sub]
  exact he _ hr _ _ hs

end Corner.FibreJet
