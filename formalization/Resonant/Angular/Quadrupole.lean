module
public import Resonant.Angular.Axis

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

def quad (p q : Field N) := br (quadrupole * p) q

def denom (N l : ℕ) : ℝ := 2*((l-1:ℕ)+parameter N)*((l-1:ℕ)+2+parameter N)

def value (N l : ℕ) : ℝ :=
  ((N:ℝ)*(((l-1:ℕ)+parameter N)+top N (l-1))/denom N l - 1) / ((N-1:ℕ):ℝ)

def spacing (N l : ℕ) : ℝ :=
  (N:ℝ)*(2*parameter N) / denom N l / ((N-1:ℕ):ℝ)

lemma denom_pos (hN : 3 ≤ N) (l : ℕ) : 0 < denom N l := by
  have := param_pos hN
  unfold denom
  positivity

lemma prev_pos (hN : 3 ≤ N) : (0:ℝ) < ((N-1:ℕ):ℝ) := by
  exact_mod_cast (show 0 < N-1 by omega)

lemma quad_br (hN : 3 ≤ N) (hp : Continuous p) (hq : Continuous q) :
    ((N-1:ℕ):ℝ)*quad p q =
      N * br (axis (pole N) * p) (axis (pole N) * q) - br p q := by
  have he : EqOn (((N-1:ℕ):ℝ) • (quadrupole * p))
      ((N:ℝ) • (axis (pole N) * (axis (pole N) * p)) - p) (sphere N) := by
    intro x hx
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.sub_apply,quadrupole,
      unit_iff.mp hx,div_one,axis]
    rw [← mul_assoc,mul_div_cancel₀ _ (prev_pos hN).ne']
    ring
  have hc : Continuous ((N:ℝ) • (axis (pole N) * (axis (pole N) * p))) :=
    continuous_const.smul ((axis_reg _).continuous.mul ((axis_reg _).continuous.mul hp))
  rw [quad,← br_smul,br_congr _ _ _ he,br_sub (by omega) hc hp hq,br_smul,axis_move,
    br_comm (axis (pole N) * q)]

lemma quad_id (hN : 3 ≤ N) (hp : Solid (l+1) p) (hq : Solid (l+1) q) :
    quad p q = (N * (((l+parameter N)*br p q + J (pole N) l p q) / denom N (l+1)) -
      br p q) / ((N-1:ℕ):ℝ) := by
  have h := axis_square hN (pole_mem (by omega)) hp hq
  change denom N (l+1) * _ = _ at h
  rw [← h,mul_div_cancel_left₀ _ (denom_pos hN _).ne',← quad_br hN hp.reg.continuous hq.reg.continuous,
    mul_div_cancel_left₀ _ (prev_pos hN).ne']

theorem principal (hN : 3 ≤ N) (hq : Solid (l+1) q) :
    quad (gegen (pole N) (l+1)) q = value N (l+1) * br (gegen (pole N) (l+1)) q := by
  rw [quad_id hN (solid _ _) hq,J_top (pole_mem (by omega)),value,Nat.add_sub_cancel]
  ring

theorem gap (hN : 3 ≤ N) (hp : Solid (l+1) p) (ho : br (gegen (pole N) (l+1)) p = 0) :
    quad p p ≤ (value N (l+1) - spacing N (l+1)) * br p p := by
  have h := J_gap hN (pole_mem (by omega)) hp ho
  have hd := denom_pos hN (l+1)
  have hn := prev_pos hN
  rw [quad_id hN hp hp]
  apply le_trans (b := (N * (((l+parameter N)*br p p +
    (top N l - 2*parameter N) * br p p) / denom N (l+1)) - br p p) / ((N-1:ℕ):ℝ)) (by gcongr)
  rw [value,spacing,Nat.add_sub_cancel]
  exact le_of_eq (by ring)


end Corner.Angular
