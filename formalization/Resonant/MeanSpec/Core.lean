module
public import Resonant.MeanSpec.Read

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}
def driftR (d : Data N) (D : Set (E N)) (Λ : Refs N) (p : Field N) :=
  Virial.drift (d.mean p) (baseR d D Λ p)

lemma core_estimate (J : Sheet v d S D Λ) (hv : Calibrated v) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ q ∈ S, JetEq D (Lap p) (Lap q) →
      ∀ x ∈ coreTube d D h, x ∈ d.closed →
      |zR d D Λ p h x - zR d D Λ q h x| ≤ h^n ∧
      |driftR d D Λ p h x - driftR d D Λ q h x| ≤ h^n := by
  obtain ⟨A,hA⟩ := reads J
  filter_upwards [adjusted_bound J hA (n+1),virial J,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)] with h ha hu hh p hp q hq he x hx hc
  have H : Linked v (d.mean p) (d.mean q) D (baseR d D Λ p) (baseR d D Λ q) :=
    ⟨J.geom hp,J.geom hq,J.label,J.label,fun _ _ _ => rfl,he,J.reference hp,J.reference hq⟩
  have h₀ := hA.1 _ hp
  have h₀' := hA.1 _ hq
  unfold zR driftR
  obtain ⟨y,hy,r,hr,rfl⟩ := hx
  let s := r / h
  have he : h*s = r := mul_div_cancel₀ _ hh.1.ne'
  rw [← he] at hc ⊢
  have hs : |h*s| ≤ Real.sqrt h := he.symm ▸ abs_le.mpr hr
  obtain ⟨h₁,h₂⟩ := ha _ hp _ (J.label.1 hy) _ hs
  obtain ⟨h₃,h₄⟩ := ha _ hq _ (J.label.1 hy) _ hs
  rw [show d.atR = (d.mean p).atR from rfl]
  rw [H.cancel hv h₀ h₀' hy (2*(n+1+2)),H.drift hv h₀ h₀' (hu _ hp) (hu _ hq) hy hc hc (2*(n+1+2))]
  have hp' := hh.1
  have hi := mul_le_mul_of_nonneg_left (show 4*h ≤ 1 by linarith [hh.2]) (pow_nonneg hp'.le n)
  exact ⟨(abs_sub ..).trans ((add_le_add h₁ h₃).trans (by rw [pow_succ]; linarith [mul_nonneg (pow_nonneg hp'.le n) hp'.le])),
    (abs_sub ..).trans ((add_le_add h₂ h₄).trans (by rw [pow_succ]; linarith))⟩


end Corner.MeanSpec
