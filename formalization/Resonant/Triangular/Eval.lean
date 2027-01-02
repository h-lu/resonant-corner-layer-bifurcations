module
public import Resonant.Triangular.Cut

@[expose] public noncomputable section
namespace Corner.Triangular
open Finset
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {X R : Type*} [AddCommMonoid X] [Semiring R] [Module R X] {n m i j : ℕ} {h : R}


lemma succ (n : ℕ) (h : R) (f : ℕ → X) :
    eval (n+1) h f = eval n h f + h^n • f n := sum_range_succ _ _

lemma tail (n : ℕ) (h : R) (f : ℕ → X) :
    eval (n+1) h f = f 0 + h • eval n h (fun i => f (i+1)) := by
  simp only [eval,sum_range_succ',pow_zero,one_smul,Finset.smul_sum,smul_smul,pow_succ']
  rw [add_comm]

lemma split (n m : ℕ) (h : R) (f : ℕ → X) :
    eval (n+m) h f = eval n h f + h^n • eval m h (fun i => f (n+i)) := by
  simp only [eval,sum_range_add,Finset.smul_sum,smul_smul,pow_add]

lemma add (n : ℕ) (h : R) (f g : ℕ → X) :
    eval n h (fun i => f i + g i) = eval n h f + eval n h g := by
  simp only [eval,smul_add,sum_add_distrib]

lemma smul (n : ℕ) (h : R) (f : ℕ → X) (a : R) [SMulCommClass R R X] :
    eval n h (fun i => a • f i) = a • eval n h f := by
  simp only [eval,Finset.smul_sum,smul_comm a]

lemma compose (n : ℕ) (h : R) (f : ℕ → ℕ → X) :
    eval n h (fun i => eval n h (f i)) =
      eval n h (diagonal f) + h^n • high n h f := by
  rw [← separate]
  simp only [eval,Finset.smul_sum,smul_smul,pow_add]

lemma zero (n : ℕ) (h : R) : eval n h (fun _ => (0:X)) = 0 := by simp [eval]

lemma one_term (n : ℕ) (h : R) (f : ℕ → X) (hz : ∀ i, f (i+1) = 0) :
    eval (n+1) h f = f 0 := by simp only [tail,hz,zero,smul_zero,add_zero]

lemma two_terms (n : ℕ) (h : R) (f : ℕ → X) (hz : ∀ i, f (i+2) = 0) :
    eval (n+2) h f = f 0 + h • f 1 := by
  rw [tail,one_term _ _ _ hz]

lemma cancel {X : Type*} [AddCommGroup X] [Module R X] (n : ℕ) (h : R) (f g : ℕ → X)
    (hz : f 0 = 0) (hc : ∀ i, f (i+1) + g i = 0) :
    eval (n+1) h f + h • eval (n+1) h g = h^(n+1) • g n := by
  rw [tail,succ n h g,smul_add,← add_assoc,hz,zero_add,← smul_add,← add]
  simp only [hc,zero,smul_zero,zero_add,smul_smul,pow_succ']


end Corner.Triangular
