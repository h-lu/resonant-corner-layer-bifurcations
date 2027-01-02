module
public import Resonant.Duo.Loss

@[expose] public noncomputable section
namespace Corner.Duo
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


lemma combine (T : Op S) (a : ℝ) (u w : graph S.A) (α : ℂ) :
    defect T a (u + α • w) = defect T a u + α • defect T a w := by
  rw [defect,map_add,map_smul]
  rfl

lemma Residual.add (hu : Residual M h T a ε u) (hw : Residual M h T a ε w)
    (hα : ‖α‖ ≤ 1) : Residual M h T a (2 * ε) (u + α • w) := by
  intro z
  rw [combine,inner_add_right,inner_scale_right]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  exact (add_le_add (hu z) ((mul_le_of_le_one_left (norm_nonneg _) hα).trans
    (hw z))).trans_eq (by ring)

structure Independent (u w : graph S.A) (b : ℝ) : Prop where
  lower : b ≤ Rayleigh.mass u
  upper : b ≤ Rayleigh.mass w
  mixed : ‖⟪J S.A u,J S.A w⟫_ℂ‖ ≤ b/4

lemma Independent.swap (H : Independent u w b) : Independent w u b :=
  ⟨H.upper,H.lower,by rw [norm_inner_symm]; exact H.mixed⟩

lemma Independent.bound (H : Independent u w b) (hα : ‖α‖ ≤ 1) :
    b/2 ≤ Rayleigh.mass (u + α • w) := by
  have hm : ‖⟪J S.A u,J S.A (α • w)⟫_ℂ‖ ≤ b/4 := by
    rw [map_smul,inner_smul_right,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hα).trans H.mixed
  have he := (Complex.abs_re_le_norm _).trans hm
  rw [← Rayleigh.mass_eq,map_add,inner_add_left,inner_add_right,inner_add_right,
    ← inner_conj_symm (𝕜 := ℂ) (J S.A (α • w)) (J S.A u),
    Complex.add_re,Complex.add_re,Complex.add_re,Complex.conj_re,Rayleigh.mass_eq,Rayleigh.mass_eq]
  have hh : 0 ≤ Rayleigh.mass (α • w) := sq_nonneg _
  linarith only [hh,H.lower,abs_le.mp he]

lemma cancel (h : ‖α‖ ≤ ‖β‖) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ α + c*β = 0 := by
  by_cases hb : β = 0
  · have ha : α = 0 := norm_le_zero_iff.mp (by simpa [hb] using h)
    exact ⟨0,by simp,by simp [ha]⟩
  exact ⟨-(α/β),by rw [norm_neg,norm_div,div_le_iff₀ (norm_pos_iff.mpr hb),one_mul]; exact h,
    by rw [neg_mul,div_mul_cancel₀ _ hb,add_neg_cancel]⟩

lemma avoid_one (R : Resolution P) (i : ℕ) (H : Independent u w b)
    (hu : Residual M h P.T a ε u) (hw : Residual M h P.T a ε w)
    (hx : ‖coeff R u i‖ ≤ ‖coeff R w i‖) :
    ∃ z, b/2 ≤ Rayleigh.mass z ∧ Residual M h P.T a (2 * ε) z ∧ coeff R z i = 0 := by
  obtain ⟨α,hα,he⟩ := cancel hx
  refine ⟨_,H.bound hα,hu.add hw hα,?_⟩
  rw [coeff,map_add,map_smul,inner_add_right,inner_smul_right]
  exact he


end Corner.Duo
