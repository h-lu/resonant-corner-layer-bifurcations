module
public import Resonant.Polarization.Head

@[expose] public noncomputable section
namespace Corner.Polarization
open Set Filter Topology Equiv
open scoped Classical ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {j k n N : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {f : B → ℝ} {x : B} {A : B [×n]→L[ℝ] ℝ} {c ε : ℝ}

lemma adjacent (hf : ContDiffAt ℝ (↑(n+1)) f x) (z : Fin (n+1) → B) (i : Fin n) :
    iteratedFDeriv ℝ (n+1) f x (z ∘ swap i.castSucc i.succ) =
      iteratedFDeriv ℝ (n+1) f x z := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact head hf z
    | succ i =>
      have h₁ := hf.differentiableAt_iteratedFDeriv (m := n+1) (by exact_mod_cast Nat.lt_succ_self _)
      rw [h₁.iteratedFDeriv_succ_apply_left',h₁.iteratedFDeriv_succ_apply_left' (m := z)]
      have ht : Fin.tail (z ∘ swap i.succ.castSucc i.succ.succ) =
          Fin.tail z ∘ swap i.castSucc i.succ := by
        funext j
        change z (swap i.castSucc.succ i.succ.succ j.succ) = z (swap i.castSucc i.succ j).succ
        simp [swap_apply_def,apply_ite Fin.succ]
      rw [ht]
      have he : (fun y => iteratedFDeriv ℝ (n+1) f y (Fin.tail z ∘ swap i.castSucc i.succ)) =ᶠ[𝓝 x]
          (fun y => iteratedFDeriv ℝ (n+1) f y (Fin.tail z)) :=
        ((hf.of_le (show (↑(n+1):ℕ∞ω) ≤ ↑(n+2) by exact_mod_cast Nat.le_succ _)).eventually
          (by simp)).mono fun _ hy => ih hy _ _
      rw [he.fderiv_eq,Function.comp_apply,swap_apply_of_ne_of_ne
        (show (0 : Fin (n+2)) ≠ i.succ.castSucc from Ne.symm (Fin.succ_ne_zero i.castSucc)) (Ne.symm (Fin.succ_ne_zero i.succ))]

def Invariant (A : B [×n]→L[ℝ] ℝ) :=
  ∀ z : Fin n → B, ∀ σ : Perm (Fin n), A (z ∘ σ) = A z

lemma invariant (hf : ContDiffAt ℝ (n:ℕ∞ω) f x) :
    Invariant (iteratedFDeriv ℝ n f x) := by
  intro z σ
  cases n with
  | zero => rw [Subsingleton.elim (z ∘ σ) z]
  | succ n =>
    have hm : σ ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hm using Submonoid.closure_induction generalizing z with
    | mem a h =>
      obtain ⟨i,rfl⟩ := h
      exact adjacent hf z i
    | one => rfl
    | mul a b _ _ ha hb => exact (hb (z ∘ a)).trans (ha z)

lemma ray {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : B → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (x : B) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f (t • x)) 0 =
      iteratedFDeriv ℝ n f 0 (fun _ => x) := by
  have hc (t : ℝ) : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa using (hasDerivAt_id' t).smul_const x
  simpa using Directional.along (F := f) (k := n) (t := 0) hc
    (by simpa using hf.of_le (show (n:ℕ∞ω) ≤ ∞ by simp))

end Corner.Polarization
