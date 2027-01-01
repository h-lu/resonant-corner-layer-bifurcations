module
public import Resonant.Azimuth.Spectrum

@[expose] public noncomputable section
namespace Corner.Rayleigh
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}

def energy (A : Op S) (u : graph S.A) := (⟪u,A u⟫_ℂ).re

def mass (u : graph S.A) := ‖J S.A u‖^2

lemma mass_pos (hu : u ≠ 0) : 0 < mass u := sq_pos_of_pos (Meridian.norm_pos hu)

lemma real_pair (s : ℂ) (a : ℝ) : (conj s * ((a:ℂ)*s)).re = a*‖s‖^2 := by
  rw [mul_left_comm,mul_comm (conj s),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul,Complex.ofReal_re]

lemma energy_add (T : Op S) (a : ℝ) (u : graph S.A) :
    energy (plus S T a) u = energy T u + a*mass u := plus_self T a u

lemma hermitian (P : Problem S) (u w : graph S.A) :
    (⟪u,P.T w⟫_ℂ).re = (⟪w,P.T u⟫_ℂ).re := by
  rw [← P.symm,← inner_conj_symm (𝕜 := ℂ) (P.T u) w,Complex.conj_re]

lemma eigen_left (he : P.Eigen a u) (w : graph S.A) :
    ⟪u,P.T w⟫_ℂ = (a:ℂ)*⟪J S.A u,J S.A w⟫_ℂ := by
  rw [← P.symm,show P.T u = _ from he,inner_scale_left,Complex.conj_ofReal,dual_pair']

def synth (R : Resolution P) (I : Finset ℕ) (c : ℕ → ℂ) :=
  ∑ j ∈ I, c j • R.vec j

lemma read (R : Resolution P) (I : Finset ℕ) (c : ℕ → ℂ) (hj : j ∈ I) :
    ⟪R.basis j,J S.A (synth R I c)⟫_ℂ = c j := by
  simp only [synth,map_sum,map_smul,R.image]
  exact R.basis.orthonormal.inner_right_sum _ hj

lemma pairing (R : Resolution P) (I : Finset ℕ) (c : ℕ → ℂ)
    (hw : ∀ j ∈ I, ⟪R.basis j,J S.A w⟫_ℂ = c j) :
    (⟪synth R I c,P.T w⟫_ℂ).re = ∑ j ∈ I, R.val j * ‖c j‖^2 := by
  rw [synth,sum_inner,Complex.re_sum]
  exact Finset.sum_congr rfl fun j hj => by
    rw [inner_scale_left,eigen_left (R.eig j),R.image,hw j hj,real_pair]

lemma mass_pair (R : Resolution P) (I : Finset ℕ) (c : ℕ → ℂ)
    (hw : ∀ j ∈ I, ⟪R.basis j,J S.A w⟫_ℂ = c j) :
    (⟪J S.A (synth R I c),J S.A w⟫_ℂ).re = ∑ j ∈ I, ‖c j‖^2 := by
  simp only [synth,map_sum,map_smul,R.image,sum_inner,Complex.re_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [inner_smul_left,hw j hj,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma mass_synth (R : Resolution P) (I : Finset ℕ) (c : ℕ → ℂ) :
    mass (synth R I c) = ∑ j ∈ I, ‖c j‖^2 := by
  rw [← mass_pair R I c (w := synth R I c) (fun _ hj => read R I c hj),
    inner_self_eq_norm_sq_to_K]
  change _ = ((‖J S.A (synth R I c)‖:ℂ)^2).re
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  rfl

end Corner.Rayleigh
