module
public import Resonant.Scalar.Extension
public import Resonant.Germ.Splitting
public import Resonant.Scalar.Regular

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Corner.Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


abbrev State (A : Type) [NormedCommRing A] [NormedAlgebra ℝ A] := Param A × ℝ × ℝ

def mu (p : Param A) (s y : ℝ) := s * level (p,y/s)
def hol (p : Param A) (s : ℝ) := (series A).extended p s

structure Around (p : Param A) (a s r : ℝ) : Prop where
  horizontal : 0 < a
  vertical : 0 < s
  radius : 0 < r
  inside : r < s*(series A).r
  center : Center p
  bound : |(form A).bottom p s| < r^2/2

structure LineAt (p : Param A) (a s u l y : ℝ) : Prop where
  real : RealAt (p,y/s)
  preimage : |(form A).back p a s y| < u
  bound : |mu p s y| < l/3

def DiskAt (p : Param A) (s : ℝ) (z : ℂ) :=
  ContDiffAt ℝ ω (Function.uncurry (series A).level) (p,z/(s:ℂ))

structure Domain (p : Param A) (a s u l r : ℝ) : Prop extends Around p a s r where
  line : ∀ y : ℝ, |y| ≤ r → LineAt p a s u l y
  disk : ∀ z : ℂ, ‖z‖ ≤ r → DiskAt p s z

def Interior (p : Param A) (a s u l r : ℝ) :=
  ∀ᶠ w : State A in 𝓝 (p,a,s), Domain w.1 w.2.1 w.2.2 u l r

variable {p : Param A} {a s u l r y : ℝ}

lemma LineAt.real_level (h : LineAt p a s u l y) :
    hol p s y = (mu p s y : ℂ) :=
  (series A).extended_real h.real.agrees

lemma LineAt.relative (h : LineAt p a s u l y) (hs : 0 < s) :
    mu p s y = y * ratio (p,y/s) := by
  rw [mu,h.real.split,← mul_assoc,mul_div_cancel₀ _ hs.ne']

lemma LineAt.sign (h : LineAt p a s u l y) (hs : 0 < s) (hy : y ≠ 0) :
    0 < mu p s y * y := by
  rw [h.relative hs,mul_right_comm,← sq]
  exact mul_pos (sq_pos_of_ne_zero hy) h.real.positive

lemma LineAt.recover (h : LineAt p a s u l y) (ha : 0 < a) (hs : 0 < s) :
    (form A).out p a s ((form A).back p a s y) = y := by
  have h₁ : (form A).Y (p,(form A).X (p,y/s)) = y/s := h.real.right
  rw [Morse.out,Morse.back,mul_div_cancel_left₀ _ ha.ne',h₁,mul_div_cancel₀ _ hs.ne']

lemma LineAt.valid (h : LineAt p a s u l y) (ha : 0 < a) :
    Valid (p,(form A).back p a s y / a) := by
  rw [Morse.back,mul_div_cancel_left₀ _ ha.ne']
  exact h.real.valid

lemma branch_eq_at (p : Param A) (s y : ℝ) (ha : 0 < a) :
    mu p s y = s * branch (p,(form A).back p a s y / a) := by
  rw [Morse.back,mul_div_cancel_left₀ _ ha.ne']
  rfl

lemma Interior.domain (h : Interior p a s u l r) : Domain p a s u l r := by
  unfold Interior at h
  exact h.self_of_nhds

end Corner.ScalarModel
