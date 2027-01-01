module
public import Resonant.Optic.Volume

@[expose] public noncomputable section
namespace Corner.Optic
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ}
  {R : Model (N-1) ≃ₗᵢ[ℝ] E N} {p₀ q₀ ξ₀ : E (N-1)} {x₀ : E N}
  {Φ : E (N-1) → E N} {Ψ : E N → E (N-1)} {U : E N →L[ℝ] E (N-1)}
open RefBuild (coord_zero)
variable {Z : Base B ρ x₀}
open RayPath (spatial Symbol)
open WavePhase (Phase)
variable {A : Symbol n} {F : Phase A} {z₀ p₁ : E n}

def eval (F : Phase A) (u p : E n) := A.H (u,spatial F.S (u,p))

structure Law (F : Phase A) (ξ : E n) : Prop where
  inner : ∀ p : E n, ‖p‖ ≤ 1/2 → eval F ξ p ≤ 1/2
  shell : ∀ p ∈ WavePhase.shell n, eval F ξ p = ‖p‖^2
  outer : ∀ p : E n, ‖p‖ ∈ Icc (2:ℝ) 4 → 2 ≤ eval F ξ p

lemma law (F : Phase A) : ∀ᶠ ξ in 𝓝 0, Law F ξ := by
  have hc : Continuous (fun z : RayPath.State n => eval F z.1 z.2) :=
    A.reg.continuous.comp (continuous_fst.prodMk (RayPath.spatial_reg F.smooth).continuous)
  have h₁ : ∀ᶠ ξ in 𝓝 0, ∀ p ∈ closedBall (0:E n) (1/2), eval F ξ p ≤ 1/2 := by
    apply (isCompact_closedBall ..).eventually_forall_of_forall_eventually
    intro p hp
    rw [mem_closedBall,dist_zero_right] at hp
    apply (hc.continuousAt.eventually (gt_mem_nhds (a := (1/2:ℝ)) (by
      change eval F 0 p < 1/2
      rw [eval,F.center,A.origin]
      nlinarith [norm_nonneg p]))).mono
    exact fun _ h => le_of_lt h
  have h₂ : ∀ᶠ ξ in 𝓝 0, ∀ p ∈ WavePhase.shell n, eval F ξ p = ‖p‖^2 :=
    (WavePhase.shell_compact n).eventually_forall_of_forall_eventually F.exactOn
  have hk : IsCompact {p : E n | ‖p‖ ∈ Icc (2:ℝ) 4} :=
    (isCompact_closedBall (0:E n) 4).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm)
      fun p hp => by rw [mem_closedBall,dist_zero_right]; exact hp.2
  have h₃ : ∀ᶠ ξ in 𝓝 0, ∀ p : E n, ‖p‖ ∈ Icc (2:ℝ) 4 → 2 ≤ eval F ξ p := by
    apply hk.eventually_forall_of_forall_eventually
    intro p hp
    apply (hc.continuousAt.eventually (lt_mem_nhds (a := (2:ℝ)) (by
      change 2 < eval F 0 p
      rw [eval,F.center,A.origin]
      nlinarith [show 2 ≤ ‖p‖ from hp.1]))).mono
    exact fun _ h => le_of_lt h
  filter_upwards [h₁,h₂,h₃] with ξ h g l
  exact ⟨fun p hp => h p (by rwa [mem_closedBall,dist_zero_right]),g,l⟩

lemma four (hp : 4 ≤ ‖p₁‖) : ‖(4/‖p₁‖) • p₁‖ = 4 := by
  have hn : 0 < ‖p₁‖ := by linarith
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ hn.ne']

lemma Law.large (h : Law F z₀) (hp : 2 ≤ ‖p₁‖) : 2 ≤ eval F z₀ p₁ := by
  rcases le_total ‖p₁‖ 4 with ht | ht
  · exact h.outer p₁ ⟨hp,ht⟩
  have he (p : E n) (h : 3 ≤ ‖p‖) : eval F z₀ p = A.H (z₀,p) := by
    rw [eval,WavePhase.spatial_eq (F.tail (z₀,p) h),WavePhase.lin_spatial]
  have hq := four ht
  have hr := h.outer _ (show ‖(4/‖p₁‖) • p₁‖ ∈ Icc (2:ℝ) 4 by rw [hq]; norm_num)
  rw [he _ (by linarith),A.scale] at hr
  rw [he _ (by linarith)]
  have hn : 0 < ‖p₁‖ := by linarith
  have ht' : 4/‖p₁‖ ≤ 1 := (div_le_one hn).mpr ht
  have hu : 0 ≤ 4/‖p₁‖ := by positivity
  by_contra! hlt
  nlinarith [mul_lt_mul_of_pos_left hlt (show 0 < (4/‖p₁‖)^2 by positivity)]

lemma Law.level (h : Law F z₀) (p : E n) : eval F z₀ p ≤ 1 ↔ ‖p‖ ≤ 1 := by
  rcases le_total ‖p‖ (1/2) with hp|hp
  · exact iff_of_true (by linarith [h.inner p hp]) (by linarith)
  rcases le_total ‖p‖ 2 with hq|hq
  · rw [h.shell p ⟨hp,hq⟩]
    constructor <;> intro hx <;> nlinarith
  exact iff_of_false (by linarith [h.large hq]) (by linarith)

end Corner.Optic
