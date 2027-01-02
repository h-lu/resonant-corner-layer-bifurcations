module
public import Resonant.PulseArc.Normalized

@[expose] public noncomputable section
namespace Corner.PulseArc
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
variable {κ β θ q P Q : ℝ} {hh : Down p.H}
open Corner.Separation
open Pulse
variable {r₂ r₃ : Controls} {Ξ' : ℕ → Controls → ScalarChart N}
open Turning
variable {g₁ y₁ c₁ f₁ h₁ : ℕ → Controls → Line} {η ξ δ : ℝ}

lemma Curve.acceleration (h : Curve hh f₁ q a) :
    ∀ᶠ Q : ℝ in atTop, ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ r, Box r → ∀ t : ℝ, |t| ≤ p.H i^Q →
      |iteratedDeriv 2 (f₁ i r) t - (-2*a^2)| ≤ ε := by
  obtain ⟨C,hC,he⟩ := h.regular.drift 2
  filter_upwards [eventually_ge_atTop q,eventually_gt_atTop C] with Q hq hQ ε hε
  filter_upwards [he,h.limit.close (half_pos hε),inside hh hq,
    (Control.width hh hC hQ).eventually (gt_mem_nhds (half_pos hε))]
    with i hi hj hk hl r hr t ht
  have h₀ := hh.1 i
  have hd := Bound.real.mp (hi t (hk _ ht) 0 (hk 0 (by rw [abs_zero]; positivity))) r hr
  have hv : |iteratedDeriv 2 (f₁ i r) t - iteratedDeriv 2 (f₁ i r) 0| ≤ ε/2 := by
    have hs := hd.1
    rw [sub_zero] at hs
    exact hs.trans ((mul_le_mul_of_nonneg_left ht (by positivity :
      0 ≤ 1+C*p.H i^(-C))).trans (le_of_lt hl))
  exact (abs_sub_le _ (iteratedDeriv 2 (f₁ i r) 0) _).trans
    ((add_le_add hv (hj r hr).le).trans_eq (add_halves ε))

lemma Curve.shape (h : Curve hh f₁ q a) (ha : 0 < a)
    (hs : approaches hh (fun i r => deriv (Ξ i r).b 0) (2*a)) :
    ∀ᶠ Q : ℝ in atTop, ∀ ε > (0:ℝ), ε ≤ a^2/4 → ∀ᶠ i in atTop, ∀ r, Box r →
      Shape (f₁ i r) (p.H i^Q) (deriv (Ξ i r).b 0) ε := by
  have hb := hs.close ha
  have hc : approaches hh (fun i r => (deriv (Ξ i r).b 0)^2/2) (2*a^2) := by
    unfold approaches at hs
    have ht := (hs.pow 2).div_const 2
    rwa [show (2*a)^2/2 = 2*a^2 by ring] at ht
  filter_upwards [h.acceleration,eventually_ge_atTop q] with Q hQ hq ε hε hδ
  filter_upwards [hQ _ (half_pos hε),h.tiny.tiny hh ha Q,hb,hc.close (half_pos hε),
    h.regular.regular,inside hh hq] with i hi hj hk hl hm hn r hr
  have hd : a ≤ deriv (Ξ i r).b 0 := by linarith only [(abs_lt.mp (hk r hr)).1]
  refine (hj r hr).shape ha ⟨Real.rpow_pos_of_pos (hh.1 i) _,ha.trans_le hd,
    hδ.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha.le hd _) (by norm_num)),
    ?_,?_⟩ hd
  · intro t ht
    simpa only [FiniteMean.move_zero] using (hm r r hr hr).self_of_nhds t (hn _ ht)
  intro t ht
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hi _ hr _ ht),abs_lt.mp (hl _ hr)]

lemma DataOn.shapes (h : DataOn hh Ξ q a) :
    ∀ᶠ Q : ℝ in atTop, ∀ ε > (0:ℝ), ε ≤ a^2/4 → ∀ᶠ i in atTop, ∀ r, Box r →
      let d := deriv (Ξ i r).b 0
      a ≤ d ∧ Shape (Ξ i r).m (p.H i^Q) d ε ∧ Shape (Ξ i r).normalized (p.H i^Q) d ε := by
  filter_upwards [h.raw.shape h.pos h.speed,h.rescaled.shape h.pos h.speed]
    with Q hr hn ε hε hδ
  filter_upwards [h.speed.close h.pos,hr _ hε hδ,hn _ hε hδ] with i hi hj hk r hu
  exact ⟨by linarith only [(abs_lt.mp (hi _ hu)).1],hj _ hu,hk _ hu⟩


end Corner.PulseArc
