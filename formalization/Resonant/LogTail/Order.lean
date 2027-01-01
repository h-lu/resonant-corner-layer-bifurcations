module
public import Resonant.FrameMatch.Transport
public import Resonant.Locality.Decay
public import Resonant.Locality.Interpolate

@[expose] public noncomputable section
namespace Corner.LogTail
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster Away Isolate Locality
variable {N k n m : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {x y : E N}
    {f g u w φ : Field N} {U : Family N} {v : Normal} {β : Weight B}
    {a b c h r t s A C K L ε : ℝ} {ι : Type} {R : Regime ι}
    {Y : ι → Field N} {V : ι → X B} {ℓ : ι → ℝ}

lemma choose_order (hC : 0 < C) (hc : 0 < c) (K : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ k : ℕ, 0 < k ∧
      (C*k)^k ≤ h ^ K * (c*Rlog h)^k := by
  let L := |K|+1
  let A := C * (L+1) / Real.exp (-1)
  have hL : 0 < L := by unfold L; positivity
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (-max 1 (A/c))),self_mem_nhdsWithin] with h hl hp
  have hh : 0 < h := hp
  let z := -Real.log h
  have hz : max 1 (A/c) ≤ z := le_neg.mpr hl
  have hz' := (le_max_left ..).trans hz
  have h0 : 0 < z := by linarith
  let k := ⌈L*z⌉₊
  have hk : L*z ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ) ≤ (L+1)*z := by
    have hh : (k:ℝ) < L*z+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hu : C*k ≤ Real.exp (-1) * (c*Rlog h) := by
    have hb := (div_le_iff₀ hc).mp ((le_max_right ..).trans hz)
    have he : C * (L+1) ≤ z * c * Real.exp (-1) := (div_le_iff₀ (Real.exp_pos _)).mp hb
    have he' := mul_le_mul_of_nonneg_right he h0.le
    rw [Rlog,one_div,Real.log_inv]
    change C*k ≤ Real.exp (-1) * (c*z^2)
    linarith only [he',mul_le_mul_of_nonneg_left hk' hC.le]
  have hx : Real.exp (-1)^k ≤ h^K := by
    rw [← Real.exp_nat_mul,Real.rpow_def_of_pos hh,Real.exp_le_exp]
    have he := mul_le_mul_of_nonneg_right (show K ≤ L by unfold L; linarith [le_abs_self K]) h0.le
    unfold z at he hk
    linarith
  refine ⟨k,by exact_mod_cast (mul_pos hL h0).trans_le hk,?_⟩
  refine (pow_le_pow_left₀ (by positivity) hu k).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hx (by unfold Rlog; positivity)

lemma shrink (c : ℝ) : Tendsto (fun h => c*h*Rlog h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := Strip.shrink.const_mul (c/2)
  rw [mul_zero] at ht
  exact ht.congr' (Eventually.of_forall fun h => by ring)

end Corner.LogTail
