module
public import Resonant.Fast.Local

@[expose] public noncomputable section
namespace Corner.Fast
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
open Zoom
variable {δ : ℝ}
open Locality Outside
variable {R R₀ : ℝ}
variable {G₀ : ℕ → X B}

lemma monotone (h : a ≤ b) : strip d D a ⊆ strip d D b := by
  rintro _ ⟨y,hy,t,ht,rfl⟩
  exact ⟨y,hy,t,abs_le.mp ((abs_le.mpr ht).trans h),rfl⟩

def measureSize (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (G : ℕ → X B) (a : ℝ) (i : ℕ) (r : Controls) :=
  ‖image B p A₀ Ξ G i r‖ + ‖(pair B (vectorAt B Ξ i r) (G i) / a) • vectorAt B Ξ i r‖

lemma measure_cost (hh : Down p.H) (ch : Charts B p A₀ Ξ γ T₀ pwr) (hg : LocalInput B D p.H G₀)
    (a : ℝ) :
    Away.Rate (indexed hh ControlLine) false (point (measureSize B p A₀ Ξ G₀ a)) := by
  have h₁ := ((image_poly hh ch hg).cost hh)
  have h₂ := (ch.vector hh).cost hh
  have h₃ := (pair_left h₂ (hg.1.cost hh)).mul (Away.Cost.const _ a⁻¹)
  have h₄ := h₂.smul h₃
  simp only [← div_eq_mul_inv] at h₄
  exact Away.Rate.add h₁ h₄

lemma localized (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hL : 0 < p.L)
    (ch : Charts B p A₀ Ξ γ T₀ pwr) (hg : LocalInput B D p.H G₀) :
    ∃ δ > 0, ∃ c, ∀ᶠ i in atTop, ∀ r, Box r → ∃ u, Realizes B u (image B p A₀ Ξ G₀ i r) ∧
      System B.d (p.H i) δ (measureSize B p A₀ Ξ G₀ δ i r) (strip B.d D (c*p.H i)) u := by
  obtain ⟨b,hb,c,hc,he⟩ := Fast.confine q hv B.ok hl
  obtain ⟨c',hc',hg⟩ := hg.2
  have hh := q.built.1
  have ht : Tendsto (fun i => p.H i ^ p.L) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hL.ne'] using hh.2.2.rpow_const (Or.inr hL.le)
  refine ⟨b,hb,max c c',?_⟩
  filter_upwards [he,hg,Drift.at_zero ch hh,ht.eventually (gt_mem_nhds hb)]
    with i hi hj hs ht r hr
  obtain ⟨f,hf,hz,hk⟩ := hj
  have h := (hs r hr).slice
  have hp := hh.1 i
  refine build h hz hf hb (by linarith [h.center,le_abs_self ((Ξ i r).b 0)]) _ ?_
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  intro x hx hn
  exact ⟨le_of_not_ge fun h => hn (monotone
    (mul_le_mul_of_nonneg_right (le_max_left ..) hp.le) (hi _ hr _ hx h)),
    hk _ hx (fun h => hn (monotone (mul_le_mul_of_nonneg_right (le_max_right ..) hp.le) h))⟩



theorem image_tail (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hL : 0 < p.L)
    (ch : Charts B p A₀ Ξ γ T₀ pwr) (hg : LocalInput B D p.H G₀) (b : ℝ) :
    ∀ᶠ i in atTop, ∀ r, Box r → ∀ x : B.d.closed, x.val ∉ coreTube B.d D (p.H i) →
      |image B p A₀ Ξ G₀ i r x| ≤ p.H i ^ b := by
  obtain ⟨δ,hδ,c,he⟩ := localized q hv hl hL ch hg
  have hh := q.built.1
  obtain ⟨n,ht⟩ := times_power (measure_cost hh ch hg δ) b
  filter_upwards [he,indexed_iff.mp ht,(FiniteMean.center_limit hh).eventually
    (exterior B.ok hl hδ c n)] with i hi hj hk r hr x hx
  obtain ⟨u,hu,hs⟩ := hi r hr
  rw [← hu x]
  have hm : 0 ≤ measureSize B p A₀ Ξ G₀ δ i r := add_nonneg (norm_nonneg _) (norm_nonneg _)
  exact (hk _ hm _ hs _ x.2 hx).trans (hj (⟨r,hr⟩,⟨r,hr⟩))


end Corner.Fast
