module
public import Resonant.Doublet.Projection

@[expose] public noncomputable section
namespace Corner.Doublet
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
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}
open Passage
variable {α β α' β' : ℂ} {I : Finset ℕ} {c₀ : ℕ → ℂ}

open Duo
variable {b₁ b₂ : ℝ} {u₁ u₂ : graph S.A} {X : ℂ × ℂ}


lemma Cluster.weight (H : Cluster R M h a r K i j) (hy : P.Eigen b y)
    (hb : |b-a| < r) (hz : Match R i j u y) (hu : Residual M h P.T a ε u) (hε : 0 ≤ ε) :
    r * Real.sqrt (Rungs.weight M h (u-y)) ≤ 4 * (1+K) * ε := by
  have ht := H.inside hy hb
  have he := hz.energy ht hy hu
  have hm := (hz.outside H ht).mass H.lower hu H.pos H.short H.bound H.shift
  have hg := H.lower (u-y)
  have ha := mul_le_mul_of_nonneg_right H.shift (show 0 ≤ Rayleigh.mass (u-y) from sq_nonneg _)
  have hs := Real.sq_sqrt (weight_nn M h (u-y))
  have hh := sq_nonneg (Real.sqrt (Rungs.weight M h (u-y))-2*ε)
  have hx : Rungs.weight M h (u-y) ≤ 4*ε^2 + 4*K*Rayleigh.mass (u-y) := by
    linarith only [he,hg,ha,hs,hh]
  have hk := H.bound
  have hr := H.pos
  have hr' := pow_le_pow_left₀ hr.le H.short 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,hs]
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg r),
    mul_le_mul_of_nonneg_left hm hk,mul_le_mul_of_nonneg_right hr' (sq_nonneg ε),
    sq_nonneg ε,mul_nonneg hk (sq_nonneg ε),sq_nonneg (K*ε)]

lemma Cluster.coefficients (H : Cluster R M h a r K i j) (hy : Inside R i j y)
    (hs : Rayleigh.mass y ≤ 2*b) (hp : 0 < b)
    (hw : Independent u w b) (hu : Residual M h P.T a ε u) (hv : Residual M h P.T a ε w)
    (hz : Match R i j (mix u w X) y) (he : 32 * ε^2 * (1+K) ≤ r^2 * b) :
    ‖X‖ ≤ 4 := by
  have ht := (hz.outside H hy).mass H.lower (mix_residual hu hv X) H.pos H.short H.bound H.shift
  have h₁ : Rayleigh.mass (mix u w X - y) ≤ ‖X‖^2 * (b/4) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos H.pos)
    linarith only [ht,mul_le_mul_of_nonneg_right he (sq_nonneg ‖X‖)]
  have h₂ := mix_lower hw X
  rw [hz.pythagoras hy] at h₂
  have h₃ : ‖X‖^2 ≤ 8 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [h₁,h₂,hs]
  nlinarith only [h₃]

theorem Cluster.approx (H : Cluster R M h a r K i j) (hy : P.Eigen b₁ y)
    (hb : |b₁-a| < r) (hs : Rayleigh.mass y ≤ 2*b) (hp : 0 < b)
    (hw : Independent u w b) (hu : Residual M h P.T a ε u) (hv : Residual M h P.T a ε w)
    (he : 32 * ε^2 * (1+K) ≤ r^2 * b) (hε : 0 ≤ ε) :
    ∃ X, ‖X‖ ≤ 4 ∧ Match R i j (mix u w X) y ∧
      r * Real.sqrt (Rungs.weight M h (mix u w X - y)) ≤ 32 * (1+K) * ε := by
  have h₀ : 16 * ε^2 * (1+K) < r^2 * b := by
    linarith only [he,mul_pos (sq_pos_of_pos H.pos) hp]
  obtain ⟨X,hX⟩ := H.match_two hw hu hv h₀ y
  have hl := H.coefficients (H.inside hy hb) hs hp hw hu hv hX he
  refine ⟨X,hl,hX,(H.weight hy hb hX (mix_residual hu hv X) (by positivity)).trans ?_⟩
  have hk := H.bound
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ (1+K)*ε by positivity)]


end Corner.Doublet
