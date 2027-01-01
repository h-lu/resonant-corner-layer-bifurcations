module
public import Resonant.GauntCalc.Scale

@[expose] public noncomputable section
namespace Corner.GauntCalc
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}


lemma normalized_lower (hN : 3 ≤ N) (hw : w ∈ sphere N) (hi : 1 ≤ i) :
    (Real.sqrt (mass N) * 2^N)⁻¹ * ((↑(i+i):ℝ)^N)⁻¹ ≤
      avg (fun x => (normalized w (i+i) x)^3) := by
  have hp := size_pos hN hw (i+i)
  have hm := mass_pos (N := N) (by omega)
  have hl : 0 < (↑(i+i):ℝ) := by exact_mod_cast (show 0 < i+i by omega)
  rw [normalized,avg_scale,inv_pow,← mul_inv,
    show avg (fun x => (gegen w (i+i) x)^3) = tri w (i+i) (i+i) (i+i) by
      simp only [tri,pow_succ,pow_zero,one_mul]]
  rw [inv_mul_eq_div,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h := scale_bound hN hw hi
  rw [mul_pow] at h
  convert h using 1
  ac_rfl

lemma exponent (hN : 3 ≤ N) (hl : 1 ≤ l) :
    (l : ℝ)^(-((N-1 : ℕ) : ℝ)-3*(((N-1 : ℕ) : ℝ)-1)/2) ≤ ((l:ℝ)^N)⁻¹ := by
  have h : (3:ℝ) ≤ N := by exact_mod_cast hN
  rw [← Real.rpow_natCast,← Real.rpow_neg (by positivity),Nat.cast_sub (by omega),Nat.cast_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hl) (by linarith)

theorem gaunt (hN : 3 ≤ N) : Gaunt N := by
  have hm := mass_pos (N := N) (by omega)
  refine ⟨(Real.sqrt (mass N) * 2^N)⁻¹, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with l hl he
  refine ⟨⟨_,zonal hN l⟩, ?_⟩
  intro Y hY
  rw [zonal_unique hN hY (zonal hN l)]
  apply le_trans (mul_le_mul_of_nonneg_left (exponent hN hl) (by positivity))
  obtain ⟨i,rfl⟩ := he
  exact normalized_lower hN (pole_mem (by omega)) (by omega)


end Corner.GauntCalc
