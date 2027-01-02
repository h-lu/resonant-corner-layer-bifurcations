module
public import Resonant.FiniteMean.First
@[expose] public noncomputable section
namespace Corner.FiniteMean
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open RefBuild Physical Annulus
variable {N : ℕ} {d : Data N} {D K O A : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k l J : ℕ} {a b c ρ r s t h C L γ ε P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
  {F G : Controls → Family N} {R S : Controls → ℝ}

lemma uniform_jet (hd : Geometry d) (hf : Smooth d.closed f) (k : ℕ) :
    ∃ b, ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k f x‖ ≤ b :=
  hd.compact.exists_bound_of_continuousOn (fun x hx =>
    ((hf _ hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)

lemma variation_mul {r : Line} (hd : Geometry d) (hf : Smooth d.closed f)
    (hr : HasDerivAt r a 0) :
    FieldVariation d d.closed (fun t => r t • f) (a • f) := by
  obtain ⟨b,hb⟩ := hd.compact.exists_bound_of_continuousOn
    (show ContinuousOn f d.closed from fun x hx => (hf _ hx).continuousAt.continuousWithinAt)
  refine ⟨fun x hx => contDiffAt_const.smul (hf _ hx),first_mul hr hb,
    Eventually.of_forall (fun t x hx => contDiffAt_const.smul (hf _ hx)),?_,
    fun he => (strict_closure hd he).elim⟩
  intro k
  obtain ⟨b,hb⟩ := uniform_jet hd hf k
  apply Directional.of_remainder
  intro ε hε
  filter_upwards [(first_mul hr hb).2 ε hε] with t ht x hx
  simp only [iteratedFDeriv_const_smul_apply ((hf x hx).of_le (by simp))]
  exact ht _ hx

variable {T V₁ : Controls → Field N}

lemma square_add (hd : Geometry d) (hf : SquareJet d T k a) (hg : SquareJet d V₁ k b) :
    SquareJet d (T + V₁) k (a+b) := by
  have hadd {φ ψ : Field N} (hs : Smooth d.closed φ) (hs' : Smooth d.closed ψ)
      (h₁ : ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k φ x‖ ≤ a)
      (h₂ : ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k ψ x‖ ≤ b) :
      ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k (φ + ψ) x‖ ≤ a+b := by
    intro x hx
    rw [iteratedFDeriv_add_apply ((hs _ hx).of_le (by simp)) ((hs' _ hx).of_le (by simp))]
    exact (norm_add_le ..).trans (add_le_add (h₁ _ hx) (h₂ _ hx))
  intro u hu
  obtain ⟨hs,h₁,hv⟩ := hf u hu
  obtain ⟨hs',h₂,hw⟩ := hg u hu
  refine ⟨fun x hx => (hs x hx).add (hs' x hx),hadd hs hs' h₁ h₂,fun w hw' => ?_⟩
  obtain ⟨f,hf,hb⟩ := hv w hw'
  obtain ⟨g,hg,hc⟩ := hw w hw'
  exact ⟨f+g,variation_add hd hf hg,hadd hf.1 hg.1 hb hc⟩

lemma square_term (hd : Geometry d) (hf : Smooth d.closed f) (hr : SquareBound R a)
    (hb : ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k f x‖ ≤ b) :
    SquareJet d (fun u => R u • f) k (a*b) := by
  have mul {r : ℝ} (he : |r| ≤ a) : ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k (r • f) x‖ ≤ a*b := by
    intro x hx
    rw [iteratedFDeriv_const_smul_apply ((hf _ hx).of_le (by simp)),norm_smul,Real.norm_eq_abs]
    exact mul_le_mul he (hb _ hx) (norm_nonneg _) ((abs_nonneg _).trans he)
  intro u hu
  obtain ⟨he,hg⟩ := hr u hu
  refine ⟨fun _ hx => contDiffAt_const.smul (hf _ hx),mul he,fun w hw => ?_⟩
  obtain ⟨hd',ht⟩ := hg w hw
  exact ⟨_,variation_mul hd hf hd'.hasDerivAt,mul ht⟩


end Corner.FiniteMean
