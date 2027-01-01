module
public import Resonant.ModePrimitive.Transform

@[expose] public noncomputable section
namespace Corner.ModePrimitive
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}
open ModeCut
open SlowEnergy (Thin price price_nn)
variable {f₁ g₁ f₂ g₂ : Wave}

lemma step (hd : Strip.Valid M h) (hl : u ∈ spanModes S I)
    (hz : ∀ q ∈ I, q.2 = z) (hr : w ∈ spanModes S K) (ha : Far K z D) (hp : 0 < D)
    (k : ℕ) :
    ∃ y ∈ spanModes S K, normE M h y ≤ D⁻¹ * normE M h w ∧
      ⟪u,variation S M h k w⟫_ℂ = -⟪u,variation S M h (k+1) y⟫_ℂ := by
  obtain ⟨e,he,rfl,hh⟩ := single hl hz
  obtain ⟨f,g,H,rfl⟩ := integral hr ha hp
  exact ⟨_,H.support,H.reduce ha hp M h,shift_cancel hd he hh H k⟩

lemma finite_bound (hm : ModelSmooth M) (hd : Strip.Valid M h) (ht : Thin S M h n)
    (hl : u ∈ spanModes S I) (hz : ∀ q ∈ I, q.2 = z)
    (hr : w ∈ spanModes S K) (ha : Far K z D) (hp : 0 < D) (hk : k+l ≤ n) :
    ‖⟪u,variation S M h k w⟫_ℂ‖ ≤ (D⁻¹)^l * loss M h * normE M h w * normE M h u := by
  induction l generalizing k w with
  | zero =>
    rw [pow_zero,one_mul]
    exact bound hm hd ht hk _ _
  | succ l ih =>
    obtain ⟨y,hy,hb,he⟩ := step hd hl hz hr ha hp k
    have hh := loss_nn M hd.hp
    rw [he,norm_neg]
    refine (ih hy (k := k+1) (by omega)).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
      (show 0 ≤ (D⁻¹)^l * loss M h by positivity)) (nn M h u)).trans_eq (by ring)

theorem between (hm : ModelSmooth M) (hd : Strip.Valid M h) (ht : Thin S M h n)
    (hl : u ∈ band S I) (hz : ∀ q ∈ I, q.2 = z)
    (hr : w ∈ band S K) (ha : Far K z D) (hp : 0 < D) :
    ‖⟪u,Strip.patch S M h w⟫_ℂ‖ ≤ (D⁻¹)^n * loss M h * normE M h w * normE M h u := by
  have hc := normE_cont (S := S) M h
  refine extend hl (P := fun x =>
    ‖⟪x,Strip.patch S M h w⟫_ℂ‖ ≤ (D⁻¹)^n * loss M h * normE M h w * normE M h x)
    (isClosed_le ((continuous_id (X := ↥(graph S.A))).inner (𝕜 := ℂ) (continuous_const (y := Strip.patch S M h w))).norm (continuous_const.mul hc)) fun y hy => ?_
  refine extend hr (P := fun x =>
    ‖⟪y,Strip.patch S M h x⟫_ℂ‖ ≤ (D⁻¹)^n * loss M h * normE M h x * normE M h y)
    (isClosed_le (continuous_const.inner (Strip.patch S M h).continuous).norm ((continuous_const.mul hc).mul continuous_const)) fun x hx => ?_
  exact finite_bound hm hd ht hy hz hx ha hp (k := 0) (l := n) (by omega)

end Corner.ModePrimitive
