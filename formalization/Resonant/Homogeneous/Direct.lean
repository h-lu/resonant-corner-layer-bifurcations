module
public import Resonant.Homogeneous.Split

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

lemma mul_rad_br (p q : Field N) : br (rad N p) q = br p q := by
  apply br_congr
  intro x hx
  change r2 x * p x = p x
  rw [r2,unit_iff.mp hx,one_pow,one_mul]

lemma continuous (hp : p ∈ space N l) : Continuous p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i,rfl⟩ := hp
    exact mon_ind (C := fun _ p => Continuous p) continuous_const
      (fun _ _ h j => (EuclideanSpace.proj j).continuous.mul h) i.val
  | zero => exact continuous_const
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul _ _ _ h => exact continuous_const.smul h

theorem orthogonal (hN : 3 ≤ N) (hp : p ∈ space N l) (hq : Solid m q) (hl : l < m) :
    br p q = 0 := by
  induction l using Nat.strong_induction_on generalizing p with
  | ind l ih =>
    rw [split hN] at hp
    obtain ⟨u,hu,f,hf,rfl⟩ := Submodule.mem_sup.mp hp
    change Solid l u at hu
    have hh : br u q = 0 := hu.orthogonal hq (by omega) (by omega)
    match l with
    | 0 | 1 =>
      rw [show f = 0 from hf,add_zero,hh]
    | l+2 =>
      obtain ⟨p,hpoly,rfl⟩ := hf
      have hr : Continuous (rad N p) := r2_reg.continuous.mul (continuous hpoly)
      rw [br_add (by omega) hu.reg.continuous hr hq.reg.continuous,hh,zero_add,mul_rad_br]
      exact ih l (by omega) hpoly (by omega)

lemma ext_sphere (hN : 1 ≤ N) (h : ∀ t : ℝ, ∀ x, p (t • x) = t^l * p x)
    (he : ∀ x ∈ sphere N, p x = 0) : p = 0 := by
  funext x
  by_cases hx : x = 0
  · simpa [hx,he _ (pole_mem hN)] using h 0 (pole N)
  calc
    p x = p (‖x‖ • direction x) := congrArg p (radial hx).symm
    _ = 0 := by rw [h,he _ (direction_mem hx),mul_zero]

lemma br_eq_zero (hN : 3 ≤ N) (hp : Solid l p) (he : br p p = 0) : p = 0 := by
  apply ext_sphere (by omega) hp.scale
  intro x hx
  by_contra hn
  exact (hp.square_pos (by omega) hx hn).ne' he

theorem direct (hN : 3 ≤ N) (l : ℕ) : Disjoint (harmonics N l) (low N l) := by
  rw [Submodule.disjoint_def]
  intro p hp hl
  match l with
  | 0 | 1 => exact hl
  | l+2 =>
    obtain ⟨f,hf,rfl⟩ := hl
    apply br_eq_zero hN (mem_harmonics.mp hp)
    rw [mul_rad_br]
    exact orthogonal hN hf hp (by omega)


end Corner.Homogeneous
