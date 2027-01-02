module
public import Resonant.Passage.Law

@[expose] public noncomputable section
namespace Corner.Duo
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}
open Passage
variable {α β α' β' : ℂ} {I : Finset ℕ} {c₀ : ℕ → ℂ}


def coeff (R : Resolution P) (u : graph S.A) (i : ℕ) := ⟪R.basis i,J S.A u⟫_ℂ
def signed (R : Resolution P) (a : ℝ) (w : graph S.A) (i : ℕ) :=
  if a ≤ R.val i then coeff R w i else -coeff R w i

def testSum (R : Resolution P) (a : ℝ) (w : graph S.A) (I : Finset ℕ) :=
  Rayleigh.synth R I (signed R a w)

def sumSq (R : Resolution P) (w : graph S.A) (I : Finset ℕ) :=
  ∑ i ∈ I, ‖coeff R w i‖^2

def distSum (R : Resolution P) (a : ℝ) (w : graph S.A) (I : Finset ℕ) :=
  ∑ i ∈ I, |R.val i - a| * ‖coeff R w i‖^2

def defect (T : Op S) (a : ℝ) (u : graph S.A) := plus S T (-a) u

structure Outside (R : Resolution P) (a r : ℝ) (u w : graph S.A) : Prop where
  vanish : ∀ i, |R.val i - a| < r → coeff R w i = 0
  selected : ∀ i, coeff R w i = coeff R u i ∨ coeff R w i = 0

lemma signed_norm (R : Resolution P) (a : ℝ) (w : graph S.A) (i : ℕ) :
    ‖signed R a w i‖ = ‖coeff R w i‖ := by
  unfold signed
  split_ifs <;> simp

lemma test_mass (R : Resolution P) (a : ℝ) (w : graph S.A) (I : Finset ℕ) :
    Rayleigh.mass (testSum R a w I) = sumSq R w I := by
  simp only [testSum,mass_synth,signed_norm,sumSq]

lemma test_energy (R : Resolution P) (a : ℝ) (w : graph S.A) (I : Finset ℕ) :
    energy P.T (testSum R a w I) + d * Rayleigh.mass (testSum R a w I) ≤
      distSum R a w I + (a+d) * sumSq R w I := by
  simp only [testSum,mass_synth,signed_norm,sumSq,distSum,energy_synth,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self (R.val i-a)) (sq_nonneg ‖coeff R w i‖)]

lemma component (R : Resolution P) (u : graph S.A) (a : ℝ) (i : ℕ) :
    ⟪R.vec i,defect P.T a u⟫_ℂ = ((R.val i - a:ℝ):ℂ)*coeff R u i := by
  rw [defect,plus_pair,eigen_left (R.eig i),R.image,coeff,Complex.ofReal_sub,Complex.ofReal_neg]
  ring

lemma Outside.pair (H : Outside R a r u w) (I : Finset ℕ) :
    (⟪testSum R a w I,defect P.T a u⟫_ℂ).re = distSum R a w I := by
  rw [testSum,Rayleigh.synth,sum_inner,Complex.re_sum,distSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_scale_left,component,signed]
  rcases H.selected i with he|he
  · rw [he]
    split_ifs with hx
    · rw [real_pair,abs_of_nonneg (sub_nonneg.mpr hx)]
    rw [map_neg,neg_mul,Complex.neg_re,real_pair,abs_of_neg (sub_neg.mpr (lt_of_not_ge hx)),neg_mul]
  · simp [he]


end Corner.Duo
