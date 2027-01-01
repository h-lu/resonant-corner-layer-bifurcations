module
public import Resonant.PulseLine.Freeze

@[expose] public noncomputable section
namespace Corner.PulseCoeff
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open RefBuild Physical Annulus FiniteMean
variable {N : ℕ} {d : Data N} {D K O A : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k l J : ℕ} {a b c ρ r s t h C L γ ε P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
  {F G : Controls → Family N} {R S : Controls → ℝ}

variable {m : ℕ} {j₀ : ControlLine}

abbrev curve (R : Controls → ℝ) (j : ControlLine) (a : ℝ) := R (alongControl j a)

structure Regular (R : Controls → ℝ) : Prop where
  first : CoeffBound R
  smooth : ∀ j, ContDiff ℝ ∞ (curve R j)
  bound : ∀ m, ∃ C > 0, ∀ j, |iteratedDeriv m (curve R j) 0| ≤ C

lemma Regular.mul (hR : Regular R) (hS : Regular S) : Regular (R*S) := by
  refine ⟨hR.first.mul hS.first,fun j => (hR.smooth j).mul (hS.smooth j),fun m => ?_⟩
  choose A hA ha using hR.bound
  choose B hB hb using hS.bound
  let v := fun i => (m.choose i:ℝ)*A i*B (m-i)
  have hv : 0 ≤ ∑ i ∈ Finset.range (m+1), v i := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i).le) (hB _).le
  refine ⟨1+∑ i ∈ Finset.range (m+1), v i,by positivity,fun j => ?_⟩
  change |iteratedDeriv m (curve R j * curve S j) 0| ≤ _
  rw [iteratedDeriv_mul ((hR.smooth j).contDiffAt.of_le (by simp))
    ((hS.smooth j).contDiffAt.of_le (by simp))]
  refine (Finset.abs_sum_le_sum_abs ..).trans (le_add_of_nonneg_of_le one_pos.le
    (Finset.sum_le_sum ?_))
  intro i _
  rw [abs_mul,abs_mul,Nat.abs_cast]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i j) (Nat.cast_nonneg _)) (hb _ j)
    (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hA i).le)

lemma affine (hr : CoeffBound R)
    (hs : ∀ j : ControlLine, ∃ b c : ℝ, |b| ≤ 1 ∧ |c| ≤ 1 ∧ curve R j = fun t => b + t*c) :
    Regular R := by
  refine ⟨hr,fun j => ?_,fun m => ⟨1,one_pos,fun j => ?_⟩⟩
  · obtain ⟨b,c,_,_,h⟩ := hs j
    rw [h]
    exact contDiff_const.add (contDiff_id.mul contDiff_const)
  obtain ⟨b,c,hb,hc,h⟩ := hs j
  rw [h]
  cases m with
  | zero => simpa using hb
  | succ m =>
    rw [iteratedDeriv_const_add (Nat.succ_pos m),iteratedDeriv_mul_const_field,
      iteratedDeriv_fun_id_zero]
    split <;> simp [hc]

lemma one : Regular 1 :=
  affine coeff_one (fun _ => ⟨1,0,by simp,by simp,by ext; simp [curve]⟩)

lemma coord (i : ℕ) :
    Regular (fun u => (u i).1) ∧ Regular (fun u => (u i).2) :=
  ⟨affine (coeff_coord i).1 (fun j => ⟨_,_,(j.1.2 i).1,(j.2.2 i).1,rfl⟩),
    affine (coeff_coord i).2 (fun j => ⟨_,_,(j.1.2 i).2,(j.2.2 i).2,rfl⟩)⟩


end Corner.PulseCoeff
