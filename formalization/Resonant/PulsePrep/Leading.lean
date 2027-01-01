module
public import Resonant.PulsePrep.Force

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

def slow (p : Pulses N) (d : Data N) (i : ℕ) :=
  Pairing d (p.Ψ i) (fast (p.H i) (p.f i))

theorem Stage.center_projection (q : Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W)
    (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hL : 0 < p.L) (hγ : 0 < γ)
    (hf : Freeze v p d D U A₀ γ p₀ Ξ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, SquareBound
      (fun r => projected p d A₀ Ξ i r / p.S i -
        (d₀*(r i).1 + (p.H i)^(-p.D₀)*slow p d i * (r i).2)) ε := by
  have hD : 0 < p.D₀ := by unfold Pulses.D₀; positivity
  filter_upwards [q.ratio_err hd hf 1,q.project hd hf,
    q.fast_response hv hd hl hu hL hγ hf (show 0 < ε/6 by positivity),
    q.transfer hv hd hl hu hL hγ hf (p.D₀+1) (by positivity),
    q.built.1.2.2.eventually (gt_mem_nhds (show 0 < ε/6 by positivity))]
    with i he hp h₁ h₂ hh
  have hi := q.built.1.1 i
  have h₃ := scale_box (h₂ (p.f i) (by simp)) ((p.H i)^(-p.D₀))
  rw [abs_of_pos (by positivity : 0 < (p.H i)^(-p.D₀)),← Real.rpow_add hi,
    neg_add_cancel_left,Real.rpow_one] at h₃
  rw [Real.rpow_one] at he
  have h := add_box he (add_box (mul_box h₁ (coords i).1) (mul_box h₃ (coords i).2))
  refine box_germ (enlarge h (by linarith [show p.H i < ε/6 from hh])) ?_
  intro r u hr hu'
  filter_upwards [hp r u hr hu'] with t ht
  dsimp only [test,slow] at ht ⊢
  rw [ht]
  ring

lemma flat_scale (hh : Down p.H) (hs : SeqFlat p.H (slow p d)) (hD : 0 < p.D₀) :
    ∀ᶠ i in atTop, |(p.H i)^(-p.D₀)*slow p d i| ≤ p.H i := by
  obtain ⟨C,hC,hc⟩ := hs (p.D₀+2) (by positivity)
  have ht : Tendsto (fun i => C*p.H i) atTop (𝓝 0) := by simpa using hh.2.2.const_mul C
  filter_upwards [hc,ht.eventually (gt_mem_nhds zero_lt_one)] with i he hb
  have hi := hh.1 i
  rw [abs_mul,abs_of_pos (by positivity : 0 < (p.H i)^(-p.D₀))]
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (p.H i)^(-p.D₀)))
  rw [mul_left_comm,← Real.rpow_add hi,neg_add_cancel_left,Real.rpow_two,sq,← mul_assoc]
  exact mul_le_of_le_one_left hi.le (le_of_lt hb)

theorem Stage.projected_response (q : Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W)
    (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hL : 0 < p.L) (hγ : 0 < γ)
    (hf : Freeze v p d D U A₀ γ p₀ Ξ) (hs : SeqFlat p.H (slow p d)) (hε : 0 < ε) :
    ∀ᶠ i in atTop, SquareBound
      (fun r => projected p d A₀ Ξ i r / p.S i - d₀*(r i).1) ε := by
  filter_upwards [q.center_projection hv hd hl hu hL hγ hf (half_pos hε),
    flat_scale q.built.1 hs (by unfold Pulses.D₀; positivity),
    q.built.1.2.2.eventually (gt_mem_nhds (half_pos hε))] with i hi hs ht
  have he := add_box hi (scale_box (coords i).2 ((p.H i)^(-p.D₀)*slow p d i))
  refine change_box (enlarge he (by rw [mul_one]; linarith [show p.H i < ε/2 from ht])) ?_
  intro r u _ _ t
  ring


end Corner.PulsePrep
