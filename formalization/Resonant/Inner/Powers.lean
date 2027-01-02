module
public import Resonant.Inner.Uniform

@[expose] public noncomputable section
namespace Corner.Inner
open Set Filter Topology Metric
open scoped Classical NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 500000
open MeasureTheory TopologicalSpace Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Prescription
open scoped RealInnerProductSpace
variable {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V : Family N}
  {v : Normal} {g φ : Field N} {χ : RealChart N} {M m i j k : ℕ}
  {H L T K P a b c r t h s γ p₀ d₀ J₂ β θ C ε ρ : ℝ} {ι : Type} {R : Regime ι}
  {p : Pulses N} {A₀ : Past N} {Ξ : ℕ → Controls → ScalarChart N}
  {W : Refs N} {Y : Set (Field N)} {w : Windows} {u : Code → Controls}
  {I J : ℕ → ℕ} {F : Code → ℕ → Chart N} {G : Code → Field N}

variable {H₀ : ℕ → ℝ}

lemma clock_down (hh : Down H₀) : Tendsto (moveTime H₀) (short H₀) (𝓝[>] 0) :=
  time_down (R := regime hh) (flat_zero (short_time hh))

lemma clock_band (hh : Down H₀) :
    ∀ᶠ z in short H₀, moveTime H₀ z ∈ Icc (H₀ z.1 / 2) (2 * H₀ z.1) := by
  have ht : Tendsto (fun z : ℕ × ℝ => Real.exp z.2) (short H₀) (𝓝 1) := by
    simpa only [Real.exp_zero,regime] using (flat_zero (short_time hh)).rexp
  filter_upwards [ht.eventually (Icc_mem_nhds (by norm_num : (1:ℝ)/2 < 1)
    (by norm_num : (1:ℝ) < 2))] with z hz
  have h := hh.1 z.1
  simp only [moveTime,timeH]
  constructor
  · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hz.1 h.le
  exact (mul_le_mul_of_nonneg_left hz.2 h.le).trans_eq (mul_comm ..)

/-- Exchange powers of the moving and center scales, allowing constant losses. -/
lemma swap_order (hh : Down H₀) (hab : a < b) (C : ℝ) (hc : 0 < c) :
    ∀ᶠ z in short H₀,
      C * moveTime H₀ z ^ b ≤ c * H₀ z.1 ^ a ∧
      C * H₀ z.1 ^ b ≤ c * moveTime H₀ z ^ a := by
  have ht := (flat_zero (short_time hh)).rexp
  have hr := (regime hh).rpow (sub_pos.mpr hab)
  have h₁ := ((hr.const_mul C).mul (ht.rpow_const (p := b) (Or.inl (Real.exp_pos _).ne')))
  have h₂ := ht.rpow_const (p := a) (Or.inl (Real.exp_pos _).ne')
  have hc' := h₂.const_mul c
  simp only [Real.exp_zero,Real.one_rpow,mul_zero,mul_one] at h₁ hc'
  have h₃ := hr.const_mul C
  rw [mul_zero] at h₃
  filter_upwards [h₁.eventually (Iic_mem_nhds hc),(h₃.eventually_lt hc' hc).mono fun _ h => h.le] with z h k
  change C * (H₀ z.1 ^ (b-a)) * Real.exp z.2 ^ b ≤ c at h
  change C * (H₀ z.1 ^ (b-a)) ≤ c * Real.exp z.2 ^ a at k
  have hi := hh.1 z.1
  simp only [moveTime,timeH,Real.mul_rpow hi.le (Real.exp_pos _).le]
  rw [Real.rpow_sub hi] at h k
  have hp := Real.rpow_pos_of_pos hi a
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hp,mul_assoc] at h
  rw [← mul_div_assoc,div_le_iff₀ hp,mul_assoc,mul_comm (Real.exp _ ^ a)] at k
  exact ⟨h,k⟩

lemma sum_halves {f : Field N} (ha : SupLE d (g - φ) (a/2))
    (hb : SupLE d (φ - f) (a/2)) : SupLE d (g - f) a := by
  intro x hx
  have h := abs_add_le ((g - φ) x) ((φ - f) x)
  simp only [Pi.sub_apply,sub_add_sub_cancel] at h ⊢
  exact h.trans ((add_le_add (ha x hx) (hb x hx)).trans_eq (add_halves a))

lemma sup_rev (ha : SupLE d (g - φ) a) : SupLE d (φ - g) a := by
  intro x hx
  rw [Pi.sub_apply,abs_sub_comm]
  exact ha x hx

lemma sup_increase (hg : SupLE d g a) (h : a ≤ b) : SupLE d g b :=
  fun x hx => (hg x hx).trans h

end Corner.Inner
