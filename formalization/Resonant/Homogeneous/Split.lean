module
public import Resonant.Homogeneous.Operations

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

open Physical

def harmonics (N l : ℕ) : Submodule ℝ (Field N) where
  carrier := {p | Solid l p}
  add_mem' := Solid.add
  zero_mem' := Solid.zero l
  smul_mem' a _ hp := Solid.smul hp a

lemma mem_harmonics : p ∈ harmonics N l ↔ Solid l p := Iff.rfl

lemma harmonics_le (N l : ℕ) : harmonics N l ≤ space N l := fun _ hp => solid_mem hp

instance finite_harmonics (N l : ℕ) : FiniteDimensional ℝ (harmonics N l) :=
  Submodule.finiteDimensional_of_le (harmonics_le N l)

def rad (N : ℕ) : Field N →ₗ[ℝ] Field N where
  toFun p := r2 * p
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

def low (N : ℕ) : ℕ → Submodule ℝ (Field N)
  | 0 => ⊥
  | 1 => ⊥
  | l+2 => (space N l).map (rad N)

def parts (N l : ℕ) := harmonics N l ⊔ low N l

lemma low_le (N l : ℕ) : low N l ≤ space N l := by
  match l with
  | 0 | 1 => exact bot_le
  | l+2 =>
    rintro _ ⟨p,hp,rfl⟩
    exact radial_mul hp

lemma coord_low (hp : p ∈ low N l) (i : Fin N) : coord i * p ∈ low N (l+1) := by
  match l with
  | 0 | 1 =>
    have he : p = 0 := hp
    rw [he,mul_zero]
    exact Submodule.zero_mem _
  | l+2 =>
    obtain ⟨q,hq,rfl⟩ := hp
    exact ⟨coord i * q,coord_mul hq i,mul_left_comm _ _ _⟩

lemma deriv_low (hp : Solid l p) (w : E N) : r2 * D p w ∈ low N (l+1) := by
  cases l with
  | zero =>
    rw [hp.deriv_cst,mul_zero]
    exact Submodule.zero_mem _
  | succ l => exact ⟨_,solid_mem (hp.lower w),rfl⟩

lemma coord_sol (hN : 3 ≤ N) (hp : Solid l p) (i : Fin N) :
    coord i * p ∈ parts N (l+1) := by
  have := param_pos hN
  apply (Submodule.smul_mem_iff _ (by positivity : 2*(l+parameter N) ≠ 0)).mp
  rw [← axis_standard]
  refine Submodule.mem_sup.mpr ⟨((l:ℝ)+1) • raiseOp l (standard i) p,
    (hp.raise _).smul _,_,deriv_low hp (standard i),?_⟩
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,raiseOp,
    mul_div_cancel₀ _ (by positivity : (l:ℝ)+1 ≠ 0),sub_add_cancel]

lemma coord_parts (hN : 3 ≤ N) (hp : p ∈ parts N l) (i : Fin N) :
    coord i * p ∈ parts N (l+1) := by
  obtain ⟨q,hq,f,hf,rfl⟩ := Submodule.mem_sup.mp hp
  rw [mul_add]
  exact Submodule.add_mem _ (coord_sol hN hq i)
    ((le_sup_right : low N (l+1) ≤ parts N (l+1)) (coord_low hf i))

theorem split (hN : 3 ≤ N) (l : ℕ) : space N l = harmonics N l ⊔ low N l := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (harmonics_le _ _) (low_le _ _))
  rintro _ ⟨i,rfl⟩
  have h := mon_ind (C := fun l p => p ∈ parts N l)
    ((le_sup_left : harmonics N 0 ≤ parts N 0) (show (1:Field N) ∈ harmonics N 0 from Solid.cst 1))
    (fun _ _ => coord_parts hN) i.val
  rw [deg_val] at h
  exact h


end Corner.Homogeneous
