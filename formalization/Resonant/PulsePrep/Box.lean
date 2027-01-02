module
public import Resonant.PulsePrep.Product

@[expose] public noncomputable section
namespace Corner.PulsePrep
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside Annulus FiniteMean Passage Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η χ₁ χ₂ G F : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ} {Y : Set (Field N)}
  {p : Pulses N} {A₀ W : Past N} {T : Collar d} {B K M R δ : ℝ} {i k n j : ℕ}
variable {A : Frame d D ρ} {u : Field N} {P : Coeff N} {α β : ℝ}
open Folds Reduce Locality
variable {B₀ : Base N} {Z₀ : ℝ → Field N} {Ξ : ℕ → Controls → ScalarChart N}
  {p₀ : ℝ} {u₀ w₀ : Controls}
variable {Φ Ψ₀ : Controls → Field N} {Z₁ : ℝ → Field N} {R₀ S₀ : Controls → ℝ}

lemma enlarge (hf : SquareBound R₀ a) (he : a ≤ b) : SquareBound R₀ b := by
  intro r hr
  obtain ⟨h₁,h₂⟩ := hf r hr
  exact ⟨h₁.trans he,fun u hu => ⟨(h₂ u hu).1,(h₂ u hu).2.trans he⟩⟩

lemma change_box (hf : SquareBound R₀ a)
    (he : ∀ r u, Box r → Box u → ∀ t, S₀ (move r u t) = R₀ (move r u t)) :
    SquareBound S₀ a := by
  intro r hr
  obtain ⟨h₁,h₂⟩ := hf r hr
  refine ⟨?_,fun u hu => ?_⟩
  · rw [show S₀ r = R₀ r from by simpa only [move_zero] using he r r hr hr 0]
    exact h₁
  rw [show (fun t => S₀ (move r u t)) = fun t => R₀ (move r u t) from funext (he r u hr hu)]
  exact h₂ u hu

lemma add_box (hf : SquareBound R₀ a) (hg : SquareBound S₀ b) :
    SquareBound (fun r => R₀ r + S₀ r) (a+b) := by
  intro r hr
  obtain ⟨h₁,h₂⟩ := hf r hr
  obtain ⟨h₃,h₄⟩ := hg r hr
  refine ⟨(abs_add_le ..).trans (add_le_add h₁ h₃),fun u hu => ?_⟩
  obtain ⟨hd,hb⟩ := h₂ u hu
  obtain ⟨hd',hb'⟩ := h₄ u hu
  have he := hd.hasDerivAt.add hd'.hasDerivAt
  exact ⟨he.differentiableAt,he.deriv ▸ (abs_add_le ..).trans (add_le_add hb hb')⟩

lemma scale_box (hf : SquareBound R₀ a) (b : ℝ) :
    SquareBound (fun r => b*R₀ r) (|b| * a) := by
  intro r hr
  obtain ⟨h₁,h₂⟩ := hf r hr
  refine ⟨by dsimp only; rw [abs_mul]; gcongr,fun u hu => ?_⟩
  obtain ⟨hd,hb⟩ := h₂ u hu
  have he := hd.hasDerivAt.const_mul b
  refine ⟨he.differentiableAt,?_⟩
  rw [he.deriv,abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

lemma mul_box (hf : SquareBound R₀ a) (hg : SquareBound S₀ b) :
    SquareBound (fun r => R₀ r * S₀ r) (2*(a*b)) := by
  intro r hr
  obtain ⟨h₁,h₂⟩ := hf r hr
  obtain ⟨h₃,h₄⟩ := hg r hr
  have ha := (abs_nonneg _).trans h₁
  have hb := (abs_nonneg _).trans h₃
  refine ⟨?_,fun u hu => ?_⟩
  · dsimp only
    rw [abs_mul,two_mul]
    exact (mul_le_mul h₁ h₃ (abs_nonneg _) ha).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨hd,hb⟩ := h₂ u hu
  obtain ⟨hd',hb'⟩ := h₄ u hu
  have he := hd.hasDerivAt.mul hd'.hasDerivAt
  refine ⟨he.differentiableAt,?_⟩
  change |deriv ((fun t => R₀ (move r u t)) * fun t => S₀ (move r u t)) 0| ≤ _
  rw [he.deriv,move_zero,two_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hb h₃ (abs_nonneg _) ha)
    (mul_le_mul h₁ hb' (abs_nonneg _) ha)

lemma coords (i : ℕ) :
    SquareBound (fun r => (r i).1) 1 ∧ SquareBound (fun r => (r i).2) 1 := by
  have hd (a b : ℝ) : HasDerivAt (fun t => a + t*b) b 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a
  constructor
  · intro r hr
    refine ⟨(hr i).1,fun u hu => ?_⟩
    exact ⟨(hd (r i).1 (u i).1).differentiableAt,by
      change |deriv (fun t => (r i).1 + t*(u i).1) 0| ≤ _
      rw [(hd ..).deriv]; exact (hu i).1⟩
  intro r hr
  refine ⟨(hr i).2,fun u hu => ?_⟩
  exact ⟨(hd (r i).2 (u i).2).differentiableAt,by
    change |deriv (fun t => (r i).2 + t*(u i).2) 0| ≤ _
    rw [(hd ..).deriv]; exact (hu i).2⟩


end Corner.PulsePrep
