module
public import Resonant.Homogeneous.Direct

@[expose] public noncomputable section
namespace Corner.Homogeneous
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
open Angular Module
variable {i₀ : Fin N} {σ : Fin N →₀ ℕ}

lemma scale (hp : p ∈ space N l) (t : ℝ) (x : E N) : p (t • x) = t^l * p x := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i,rfl⟩ := hp
    have h := mon_ind (C := fun l p => p (t • x) = t^l * p x)
      (by simp) (fun l p he j => by
        simp only [Pi.mul_apply,coord,PiLp.smul_apply,smul_eq_mul,he,pow_succ]
        ring) i.val
    rwa [deg_val] at h
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp only [Pi.add_apply,h₁,h₂,mul_add]
  | smul _ _ _ h => simp only [Pi.smul_apply,h,smul_eq_mul,mul_left_comm]

lemma inj_rad (hN : 1 ≤ N) (l : ℕ) : Function.Injective ((rad N).domRestrict (space N l)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  apply Subtype.ext
  apply ext_sphere hN (scale p.property)
  intro x hx
  have he : r2 x * p.val x = 0 := congrFun hp x
  rwa [r2,unit_iff.mp hx,one_pow,one_mul] at he

lemma rank_low (hN : 1 ≤ N) (l : ℕ) : finrank ℝ (low N (l+2)) = (N+l-1).choose l := by
  rw [low,← LinearMap.range_domRestrict,← (LinearEquiv.ofInjective _ (inj_rad hN l)).finrank_eq,
    rank]

instance finite_low (N l : ℕ) : FiniteDimensional ℝ (low N l) :=
  Submodule.finiteDimensional_of_le (low_le N l)

def dim (N l : ℕ) := finrank ℝ (harmonics N l)

theorem rank_split (hN : 3 ≤ N) (l : ℕ) :
    dim N l + finrank ℝ (low N l) = Nat.choose (N+l-1) l := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (harmonics N l) (low N l)
  rw [(direct hN l).eq_bot,finrank_bot,Nat.add_zero,← split hN,rank] at h
  exact h.symm

lemma dim_zero (hN : 3 ≤ N) : dim N 0 = 1 := by
  have h := rank_split hN 0
  rw [low,finrank_bot,Nat.add_zero] at h
  simpa using h

lemma dim_one (hN : 3 ≤ N) : dim N 1 = N := by
  have h := rank_split hN 1
  rw [low,finrank_bot,Nat.add_zero] at h
  simpa using h

lemma dim_succ (hN : 3 ≤ N) (l : ℕ) :
    dim N (l+2) + (N+l-1).choose l = (N+(l+2)-1).choose (l+2) := by
  rw [← rank_low (by omega)]
  exact rank_split hN _


end Corner.Homogeneous
