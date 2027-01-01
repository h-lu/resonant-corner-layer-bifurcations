module
public import Resonant.FieldEnergy.Estimate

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

def Test (v : Normal) (B : Base N) (U : Family N) (β : Weight B) (c : Line)
    (M : Fin r₀ → Cylinder) (h : ℝ) (e : Fin k → Field N) (E₀ : Fin k → Packet r₀)
    (ξ : E k) (ε : ℝ) :=
  let u := packetSum E₀ ξ
  let F := packetSquare M h u
  |c h * pairing B.d e ξ (synth e ξ) - packetPair F u| ≤ ε ∧
  ∃ Y f η, ModelInverseSquare v M h E₀ ξ Y ∧ ClassicalField B.d f ∧
    ‖coeffs B.d β.field c h e f‖ ≤ ε ∧ SupLE B.d (discrepancy B U β h e ξ η f) ε ∧
    |c h * pairing B.d e ξ f - packetPair F Y| ≤ ε

def Tested (v : Normal) (B : Base N) (U : Family N) (β : Weight B) (c : Line)
    (M : Fin r₀ → Cylinder) (h : ℝ) (e : Fin k → Field N) (E₀ : Fin k → Packet r₀)
    (ε : ℝ) :=
  (∀ i j, |entry B.d U β.field c h e i j - packetForm v M h (E₀ i) (E₀ j)| ≤ ε) ∧
  ∀ ξ : E k, ‖ξ‖ ≤ 1 → Test v B U β c M h e E₀ ξ ε

lemma Test.mono {b : ℝ} (h₀ : Test ν₀ B U β c 𝓜 h e 𝓔 ξ ε) (hle : ε ≤ b) :
    Test ν₀ B U β c 𝓜 h e 𝓔 ξ b := by
  obtain ⟨hc,Y,f,η,hY,hf,he,hd,hq⟩ := h₀
  exact ⟨hc.trans hle,Y,f,η,hY,hf,he.trans hle,fun _ hy => (hd _ hy).trans hle,hq.trans hle⟩

lemma Tested.mono {b : ℝ} (h₀ : Tested ν₀ B U β c 𝓜 h e 𝓔 ε) (hle : ε ≤ b) :
    Tested ν₀ B U β c 𝓜 h e 𝓔 b :=
  ⟨fun i j => (h₀.1 i j).trans hle,fun ξ hξ => (h₀.2 ξ hξ).mono hle⟩

lemma test_energy (P : Packets.System ν₀ 𝓜 h) (hF : MFrame ν₀ 𝓜 h I 𝓔)
    (H : Present β U c h I A₀) (hε : 0 ≤ ε)
    (ht : Tested ν₀ B U β c 𝓜 h (A₀.basis 0) 𝓔 ε) (hξ : ‖ξ‖ ≤ 1) :
    ∃ m, ModelCoefficients ν₀ 𝓜 h 𝓔 ξ m ∧ ∀ j ≤ 4,
      |coeff (A₀.sys 0) (c h) ξ j - m j| ≤
        ((k:ℝ)^2 + 1 + loss (A₀.sys 0) (c h)) * ε := by
  obtain ⟨hc,Y,f,η,hY,hf,he,hd,hq⟩ := ht.2 ξ hξ
  let u := packetSum 𝓔 ξ
  let F := packetSquare 𝓜 h u
  let m : ℕ → ℝ
    | 2 => packetForm ν₀ 𝓜 h u u / 2
    | 3 => packetPair F u / 3
    | 4 => -packetPair F Y / 2
    | _ => 0
  refine ⟨m,⟨rfl,rfl,rfl,rfl,Y,hY,rfl⟩,fun j hj => ?_⟩
  have hh := mul_nonneg (nonneg (A₀.sys 0) (c h)) hε
  have hk := mul_nonneg (sq_nonneg (k:ℝ)) hε
  interval_cases j
  · simp only [coeff,m,sub_zero,abs_zero]
    linarith
  · simp only [coeff,m,sub_zero,abs_zero]
    linarith
  · change |⟪ξ,(A₀.sys 0).block ξ⟫ / 2 - packetForm ν₀ 𝓜 h u u / 2| ≤ _
    rw [← sub_div,abs_div,abs_of_pos (two_pos : (0:ℝ)<2),read_block H]
    unfold u
    rw [read_model P hF ξ]
    linarith [quadratic_bound ht.1 hξ]
  · rw [pairing_rep H (input_real H ξ)] at hc
    change |c h * pair B (input (A₀.sys 0) ξ^2) (input (A₀.sys 0) ξ) / 3 - packetPair F u / 3| ≤ _
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
    dsimp [F,u] at *
    linarith
  · have ht' := test_bound H hξ hε hf he hd
    rw [abs_sub_comm] at ht'
    have hy := (abs_sub_le _ _ _).trans (add_le_add ht' hq)
    change |-(c h * pair B (input (A₀.sys 0) ξ^2) (response (A₀.sys 0) ξ)) / 2 -
      -packetPair F Y / 2| ≤ _
    rw [← sub_div,neg_sub_neg,abs_div,abs_of_pos (two_pos : (0:ℝ)<2),abs_sub_comm]
    dsimp [F,u] at *
    linarith

end Corner.FieldEnergy
