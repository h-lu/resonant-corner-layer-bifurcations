module
public import Resonant.Reference.Deficit
public import Resonant.Reference.LogOne

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}
variable {L : ℝ} {f g : Family N}
open Outside Physical
variable {η χ : Line} {T : Collar d} {z n' : E N}
variable {D : Set (E N)} {H : Coeff N}

lemma log_Z (d : Data N) (hh : 0 < h) (hf : DifferentiableAt ℝ (fun t => f t x) h) :
    logD 1 (fun t => Corner.Z d f t x) h =
    2 * logs 1 (f-fixed d.m) h x / h - Corner.Z d f h x := by
  have h1 := ((hf.hasDerivAt.sub_const (d.p x)).const_mul 2).div (hasDerivAt_id' h) hh.ne'
  have h2 := hf.hasDerivAt.sub_const (d.m x)
  change logD 1 ((fun t => 2 * (f t x - d.p x)) / (fun t : ℝ => t)) h =
    2 * logD 1 (fun t => f t x - d.m x) h / h - Corner.Z d f h x
  rw [log_one h1.differentiableAt,log_one h2.differentiableAt,h1.deriv,h2.deriv,Corner.Z]
  field_simp

lemma weight_arithmetic {u v v' z A B : ℝ} (hu : 0 ≤ u) (ha : 0 < A) (hb : 0 < B)
    (hv : |v| ≤ A) (hv' : |v'| ≤ B) (he : z = 2*(u+v)) :
    1*(1+u)-(4+4*A+2*B) ≤ z ∧ |z| + |2*v'-z| ≤ (4+4*A+2*B)*(1+u) := by
  have ht := abs_le.mp hv
  have hz : |z| ≤ 2*(u+A) := abs_le.mpr ⟨by linarith,by linarith⟩
  have h1 := abs_sub _ _ |>.trans (add_le_add
    (show |2*v'| ≤ 2*B by rw [abs_mul,abs_of_pos two_pos]; gcongr) hz)
  constructor
  · linarith
  nlinarith [mul_nonneg ha.le hu,mul_nonneg hb.le hu]

lemma Preliminary.weights (hf : Preliminary d T W f) (hd : Geometry d)
    (hw : Tube v d D T W) : Weights d f := by
  obtain ⟨A,hA,ha⟩ := hf.mean hw hd 0
  obtain ⟨B,hB,hb⟩ := hf.mean hw hd 1
  refine ⟨1,one_pos,4+4*A+2*B,by positivity,?_⟩
  filter_upwards [small,hf.smooth,ha,hb] with h hh hs ha hb x hx
  have ht := hh.1
  have he : Corner.Z d f h x = 2*(|d.q x|/h + (f h x - d.m x)/h) := by
    unfold Corner.Z Data.m
    ring
  rw [log_Z d ht ((at_h (hs.2 x hx)).differentiableAt (by simp)),mul_div_assoc]
  refine weight_arithmetic (div_nonneg (abs_nonneg _) ht.le) hA hB ?_ ?_ he
  · have h1 := ha x hx
    rw [Real.rpow_one,logs_zero] at h1
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
    exact h1
  have h2 := hb x hx
  rw [Real.rpow_one] at h2
  rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
  exact h2

end Corner.RefBuild
