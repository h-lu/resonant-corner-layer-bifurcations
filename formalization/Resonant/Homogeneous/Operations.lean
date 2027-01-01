module
public import Resonant.Homogeneous.Monomial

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

lemma mon_ind {C : ℕ → Field N → Prop}
    (hz : C 0 1) (hs : ∀ l p, C l p → ∀ i, C (l+1) (coord i * p))
    (σ : Fin N →₀ ℕ) : C (deg σ) (mon σ) := by
  induction σ using Finsupp.induction₂ with
  | zero => simpa [deg,mon_zero] using hz
  | add_single i b σ _ _ ih =>
    suffices ∀ c, C (deg (σ + Finsupp.single i c)) (mon (σ + Finsupp.single i c)) from this b
    intro c
    induction c with
    | zero => simpa using ih
    | succ c hc =>
      rw [Finsupp.single_add,← add_assoc,deg_add,mon_add]
      exact hs _ _ hc _

lemma one_mem : (1 : Field N) ∈ space N 0 := by
  rw [← mon_zero]
  exact mon_mem (by simp [deg])

lemma coord_mul (hp : p ∈ space N l) (i : Fin N) : coord i * p ∈ space N (l+1) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨j,rfl⟩ := hp
    rw [← mon_add]
    exact mon_mem (by rw [deg_add,deg_val])
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add p q _ _ hp hq => rw [mul_add]; exact Submodule.add_mem _ hp hq
  | smul c p _ hp => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hp

lemma axis_standard (i : Fin N) : axis (standard i) = coord i := by
  funext x
  exact (real_inner_comm _ _).trans (inner_standard x i)

lemma radial_mul (hp : p ∈ space N l) : r2 * p ∈ space N (l+2) := by
  have he : r2 * p = ∑ i : Fin N, coord i * (coord i * p) := by
    funext x
    rw [Pi.mul_apply,r2,← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rhs; rw [← vector_sum x]
    rw [inner_sum,Finset.sum_mul,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_smul_right,inner_standard]
      simp only [coord,Pi.mul_apply,mul_assoc]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => coord_mul (coord_mul hp i) i)

lemma solid_mem (hp : Solid l p) : p ∈ space N l := by
  induction l generalizing p with
  | zero =>
    have he : p = p 0 • (1 : Field N) := by
      funext x
      rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
      exact hp.constant
    rw [he]
    exact Submodule.smul_mem _ _ one_mem
  | succ l ih =>
    have he : ((l:ℝ)+1) • p = ∑ i : Fin N, coord i * D p (standard i) := by
      funext x
      have hh := hp.euler x
      conv_lhs at hh => rhs; rw [← vector_sum x]
      rw [map_sum,Nat.cast_succ] at hh
      simpa only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.mul_apply,coord,D,map_smul] using hh.symm
    have hs : ((l:ℝ)+1) • p ∈ space N (l+1) := by
      rw [he]
      exact Submodule.sum_mem _ (fun i _ => coord_mul (ih (hp.lower (standard i))) i)
    exact (Submodule.smul_mem_iff _ (by positivity : ((l:ℝ)+1) ≠ 0)).mp hs


end Corner.Homogeneous
