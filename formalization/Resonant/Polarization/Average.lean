module
public import Resonant.Polarization.Bound

@[expose] public noncomputable section
namespace Corner.Polarization
open Set Filter Topology Equiv
open scoped Classical ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {j k n N : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {f : B → ℝ} {x : B} {A : B [×n]→L[ℝ] ℝ} {c ε : ℝ}

def average (A : B [×n]→L[ℝ] ℝ) : B [×n]→L[ℝ] ℝ :=
  ((n.factorial:ℝ)⁻¹) • ∑ σ : Perm (Fin n), A.domDomCongr σ

lemma average_apply (A : B [×n]→L[ℝ] ℝ) (z : Fin n → B) :
    average A z = (n.factorial:ℝ)⁻¹ * ∑ σ : Perm (Fin n), A (z ∘ σ) := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => B) ℝ z
  change L (average A) = _
  rw [average,map_smul,map_sum]
  rfl

lemma symmetric (A : B [×n]→L[ℝ] ℝ) : Invariant (average A) := by
  intro z σ
  rw [average_apply,average_apply]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  rfl

lemma diagonal (A : B [×n]→L[ℝ] ℝ) (x : B) :
    average A (fun _ => x) = A (fun _ => x) := by
  rw [average_apply]
  simp only [Function.comp_def,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
    Fintype.card_fin,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity) _

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem coefficient {g : D → ℝ} (hg : ContDiffAt ℝ ∞ g 0) (hn : n ≤ 4)
    (T : D [×n]→L[ℝ] ℝ) (hε : 0 ≤ ε)
    (h : ∀ x : D, ‖x‖ ≤ 1 →
      |iteratedDeriv n (fun t : ℝ => g (t • x)) 0 / n.factorial - T (fun _ => x)| ≤ ε) :
    ‖((n.factorial:ℝ)⁻¹) • iteratedFDeriv ℝ n g 0 - average T‖ ≤ 4096 * ε := by
  refine bound hn ?_ hε (fun x hx => ?_)
  · intro z σ
    simp only [_root_.sub_apply,_root_.smul_apply,
      invariant (hg.of_le (show (n:ℕ∞ω) ≤ ∞ by simp)) z σ,symmetric T z σ]
  · simpa only [_root_.sub_apply,_root_.smul_apply,
      smul_eq_mul,diagonal,ray hg,div_eq_inv_mul] using h x hx

end Corner.Polarization
