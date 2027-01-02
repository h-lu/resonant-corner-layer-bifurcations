module
public import Resonant.Angular.Quadrupole

@[expose] public noncomputable section
namespace Corner.Angular
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Flatten Shell
variable {f u : Field N}

def gapConstant (N : ℕ) := parameter N/(2+parameter N)^2

lemma gapConstant_pos (hN : 3 ≤ N) : 0 < gapConstant N := by
  have := param_pos hN
  unfold gapConstant
  positivity

lemma spacing_lower (hN : 3 ≤ N) (hl : 1 ≤ l) :
    gapConstant N / (l:ℝ)^2 ≤ spacing N l := by
  have ha := param_pos hN
  have ht := denom_pos hN l
  have hn := prev_pos hN
  have hh : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hp : 0 < (l:ℝ) := by linarith
  have hu : denom N l ≤ 2*((2+parameter N)^2*l^2) := by
    rw [denom,Nat.cast_sub hl,Nat.cast_one,← mul_pow,sq,mul_assoc]
    have hs : 0 ≤ (l:ℝ)-1+parameter N := by linarith
    have h : (l:ℝ)-1+2+parameter N ≤ (2+parameter N)*l := by
      nlinarith
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (by linarith) h (by linarith) (by positivity)) (by positivity)
  have h₁ : ((N-1:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  rw [spacing,gapConstant,div_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ parameter N * ((2*((2+parameter N)^2*l^2))*N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hu h₁ hn.le (by positivity)) ha.le
    _ = _ := by ring

lemma value_bound (hN : 3 ≤ N) (l : ℕ) : |value N l| ≤ 1 := by
  have ha := param_pos hN
  have ht := denom_pos hN l
  have hn := prev_pos hN
  have hh : (3:ℝ) ≤ N := by exact_mod_cast hN
  let i : ℝ := ↑(l-1:ℕ)
  have hi : 0 ≤ i := by unfold i; positivity
  have he : i + parameter N + top N (l-1) ≤ denom N l := by
    change i + parameter N + (i+1)*(i+2*parameter N) ≤ 2*(i+parameter N)*(i+2+parameter N)
    nlinarith [mul_nonneg hi ha.le]
  have hb : N*(i+parameter N+top N (l-1))/denom N l ≤ (N:ℝ) := by
    rw [div_le_iff₀ ht]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  rw [value,abs_div,abs_of_pos hn,div_le_iff₀ hn,one_mul,Nat.cast_sub (show 1 ≤ N by omega),Nat.cast_one,abs_le]
  constructor
  · have hp : 0 ≤ N*(i+parameter N+top N (l-1))/denom N l := by unfold top; positivity
    unfold i at hp
    linarith
  · unfold i at hb
    linarith



lemma quad_smul (p q : Field N) (a : ℝ) : quad (a • p) q = a * quad p q := by
  rw [quad,mul_smul_comm,br_smul,quad]

theorem zonal_value (hN : 3 ≤ N) (hl : 1 ≤ l) (hp : Zonal N l p) (hq : Solid l q) :
    quad p q = value N l * br p q := by
  obtain _|l := l
  · omega
  rw [zonal_unique hN hp (zonal hN (l+1)),normalized,quad_smul,br_smul,principal hN hq]
  ring

theorem zonal_gap (hN : 3 ≤ N) (hl : 1 ≤ l) (hp : Zonal N l p) (hq : Solid l q) (ho : br p q = 0) :
    quad q q ≤ (value N l - gapConstant N/(l:ℝ)^2) * br q q := by
  obtain _|l := l
  · omega
  rw [zonal_unique hN hp (zonal hN (l+1)),normalized,br_smul] at ho
  have h := (size_pos hN (pole_mem (by omega)) (l+1)).ne'
  exact (gap hN hq ((mul_eq_zero.mp ho).resolve_left (inv_ne_zero h))).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (spacing_lower hN hl) _) (br_nonneg _))


end Corner.Angular
