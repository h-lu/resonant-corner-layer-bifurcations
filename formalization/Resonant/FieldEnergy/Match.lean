module
public import Resonant.FieldEnergy.Test

@[expose] public noncomputable section
namespace Corner.FieldEnergy
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : Cluster.System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open RayEnergy
open JetEnergy
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {𝓔 : Fin k → Packet r₀} {ν₀ : Normal}

lemma systems (hv : Calibrated ν₀) (hM : ∀ i, ModelSmooth (𝓜 i)) (R : Regime ι) :
    ∀ᶠ i in R.l, Nonempty (Packets.System ν₀ 𝓜 (R.h i)) := by
  obtain ⟨S,hS⟩ := Meridian.scale hv.1
  exact (R.down.eventually (Orbit.valid_all hM)).mono fun _ hd => ⟨S,hS,hd⟩

lemma gain {f : ι → ℝ} (hc : Cost R false f) (K : ℝ) :
    ∃ J > K, ∀ᶠ i in R.l, f i * R.h i ^ J ≤ R.h i ^ K := by
  obtain ⟨p,hp,ht⟩ := gain_radius hc one_pos
  refine ⟨K+p,by linarith,?_⟩
  filter_upwards [ht,R.pos] with i hi hh
  simp only [_root_.one_mul,Real.norm_eq_abs] at hi
  rw [Real.rpow_add hh,mul_left_comm,mul_comm (f i)]
  refine mul_le_of_le_one_right (by positivity) ?_
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
    (hi.trans (by norm_num))

theorem match_energy {E₀ : ι → Fin k → Packet r₀}
    (hv : Calibrated ν₀) (hM : ∀ i, ModelSmooth (𝓜 i))
    (H : FamilyBounds R β U (density N) S₀ A₁)
    (hf : ∀ᶠ i in R.l, MFrame ν₀ 𝓜 (R.h i) (S₀ i) (E₀ i) ∧
      Packets.CoversNull ν₀ 𝓜 (R.h i) (S₀ i))
    (ht : ∀ J : ℝ, ∀ᶠ i in R.l, Tested ν₀ B U β (density N) 𝓜 (R.h i)
      ((A₁ i).basis 0) (E₀ i) (R.h i ^ J)) (K : ℝ) :
    ∀ᶠ i in R.l, EnergyError ν₀ B.d U 𝓜 β.field (R.h i) (E₀ i) (A₁ i).chart (R.h i ^ K) ∧
      TaylorMatch ν₀ B.d U 𝓜 β.field (R.h i) (E₀ i) (A₁ i).chart (R.h i ^ K) := by
  have hc := (Cost.const R (4096:ℝ)).mul ((Cost.const R (1:ℝ)).add
    ((Cost.const R ((k:ℝ)^2+1)).add (loss_cost H)))
  obtain ⟨J,_,hj⟩ := gain hc K
  filter_upwards [ht J,hf,H.uniform J,H.present,systems hv hM R,R.pos,hj] with i hi hh hu ha hs hp hb
  obtain ⟨P⟩ := hs
  let b := (k:ℝ)^2 + 1 + loss ((A₁ i).sys 0) (density N (R.h i))
  have he : EnergyError ν₀ B.d U 𝓜 β.field (R.h i) (E₀ i) (A₁ i).chart
      (R.h i ^ J + b * R.h i ^ J) := by
    intro ξ hξ
    obtain ⟨m,hm,he⟩ := test_energy P hh.1 ha (by positivity) hi hξ
    exact ⟨m,hm,fun j hj => (abs_sub_le _ _ _).trans (add_le_add (hu ξ hξ j hj) (he j hj))⟩
  have hle : R.h i ^ J + b * R.h i ^ J ≤ (4096:ℝ)⁻¹ * R.h i ^ K := by
    rw [le_inv_mul_iff₀ (by norm_num : (0:ℝ)<4096)]
    change 4096 * (1+b) * R.h i ^ J ≤ _ at hb
    rwa [mul_assoc,add_mul,_root_.one_mul] at hb
  simpa only [mul_inv_cancel_left₀ (by norm_num : (4096:ℝ) ≠ 0)] using
    PacketMaps.matched P hh.1 hh.2 ha.smooth (PacketMaps.error_mono he hle)

end Corner.FieldEnergy
