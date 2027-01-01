module
public import Resonant.PulseCover.Root
public import Resonant.Inner.Classes

@[expose] public noncomputable section
namespace Corner.PulseCover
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
open Corner.Inner Prescription
variable {m₁ : ℕ} {m₂ m₃ : ℝ} {R₀ : Refs N}

lemma bound_diff (hh : 0 < h) (h₁ : SupLE d (g - V h) (C*h^(1+m₂)))
    (h₂ : SupLE d (U h - V h) (h^((1+m₂)+1)/2)) (hs : h ≤ 1)
    (hc : (C+1)*h^m₂ ≤ s/2) (hp : 0 < s) :
    ∀ z ∈ d.closed, |diff U h g z| < s := by
  intro z hz
  have h₃ := abs_add_le ((g - V h) z) ((V h - U h) z)
  have h₄ := h₃.trans (add_le_add (h₁ z hz) (sup_rev h₂ z hz))
  simp only [Pi.sub_apply,sub_add_sub_cancel,Real.rpow_add_one hh.ne',Real.rpow_add hh,
    Real.rpow_one] at h₄
  rw [diff,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hh),inv_mul_eq_div,
    div_lt_iff₀ hh,Pi.sub_apply]
  have hw := mul_le_of_le_one_right (show 0 ≤ h*h^m₂ by positivity) hs
  have hj := mul_le_mul_of_nonneg_left hc hh.le
  have hk : 0 < s*h := by positivity
  linarith only [h₄,hw,hj,hk,show 0 ≤ h*h^m₂ by positivity]

lemma lift_diff_bound (hh : 0 < h) (h₁ : SupLE d (diff U h g) s)
    (h₂ : SupLE d (U h - V h) (h^((1+m₂)+1)/2)) (hs : h ≤ c)
    (hc : s ≤ c/2 * h^m₂) :
    SupLE d (g - V h) (c*h^(1+m₂)) := by
  refine sum_halves (φ := U h) (fun z hz => ?_) (sup_increase h₂ ?_)
  · have hi := (h₁ z hz).trans hc
    rw [diff,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hh),inv_mul_eq_div,
      div_le_iff₀ hh] at hi
    rw [Real.rpow_add hh,Real.rpow_one]
    exact hi.trans_eq (by ring)
  · rw [Real.rpow_add_one hh.ne',mul_comm c]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hh.le _)) (by norm_num)



theorem recovery (hh : Down p.H) (hl : Label d D) (hz : FrozenMatch v p d D A₀)
    (hm : 2 ≤ m₁) (hr : m₂ < m₁) (hu : (m₁ : ℝ) < m₃) :
    ∀ᶠ b in atTop, ∀ᶠ z in short p.H, ∀ r, Box r →
      Sandwich (p.dataAt d r) D (adjusted p d A₀ z.1 r) b m₁ (moveTime p.H z) (p.H z.1) m₂ m₃ := by
  obtain ⟨_,_,_,_,R₀,_,_,_,_,_,hw,_,hf⟩ := hz
  obtain ⟨h₁,h₂⟩ := hw m₁ 0 ⟨hm,le_rfl,one_pos⟩
  simp only [m₀,sub_zero,one_mul] at h₁ h₂
  filter_upwards [h₂,eventually_gt_atTop 0] with b hb hb'
  obtain ⟨C,_,hC⟩ := h₁ _ hb'
  obtain ⟨c,hc,hc'⟩ := hb
  have ht := clock_down hh
  filter_upwards [ht.eventually hC,ht.eventually hc',
    ht.eventually eventually_mem_nhdsWithin,
    ht.mono_right nhdsWithin_le_nhds |>.eventually (Iic_mem_nhds hc),
    ht.mono_right nhdsWithin_le_nhds |>.eventually (Iic_mem_nhds zero_lt_one),
    matched hh hf (1 + (m₁:ℝ) + 1),
    swap_order hh hr (C+1) (show (0:ℝ) < 1/2 by norm_num),
    swap_order hh hu 1 (half_pos hc)] with z hi hj hk he he' hv h₃ h₄ r hr'
  have h₅ := h₃.1
  have h₆ := h₄.2
  rw [one_div_mul_eq_div] at h₅
  rw [one_mul] at h₆
  have ha : p.dataAt d r ∈ cubeData p d := ⟨r,hr',rfl⟩
  refine ⟨fun g hg => ?_,fun g hg hs => hj _ ha D hl _ hg ?_⟩
  · exact bound_diff hk ((hi _ ha g hg.2.1).2 D hg.1 hg.2.2) (hv r hr') he' h₅
      (Real.rpow_pos_of_pos (hh.1 z.1) _)
  · exact lift_diff_bound hk hs (hv r hr') he h₆


end Corner.PulseCover
