module
public import Resonant.Velocity.Profile

@[expose] public noncomputable section
namespace Corner.Velocity
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N : ℕ} {d : Data N} {x y z : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {ψ f g u w : Field N} {χ η : Line} {v : Normal}
  {I : Set ℝ}
open Compression
variable {U : Family N} {W : Coeff N} {p q c C M A B L : ℝ} {F G : Line}
structure Major (F : Line) : Prop where
  cont : Continuous F
  growth : PolynomialGrowth F
  pos : ∀ t, 0 ≤ F t

namespace Major

lemma const (ha : 0 ≤ a) : Major (fun _ => a) :=
  ⟨continuous_const,PolynomialGrowth.const _,fun _ => ha⟩

lemma add (hf : Major F) (hg : Major G) : Major (fun t => F t + G t) :=
  ⟨hf.cont.add hg.cont,hf.growth.add hg.growth,fun t => add_nonneg (hf.pos t) (hg.pos t)⟩

lemma mul (hf : Major F) (hg : Major G) : Major (fun t => F t * G t) :=
  ⟨hf.cont.mul hg.cont,hf.growth.mul hg.growth,fun t => mul_nonneg (hf.pos t) (hg.pos t)⟩

lemma pow (hf : Major F) (k : ℕ) : Major (fun t => F t ^ k) :=
  ⟨hf.cont.pow _,hf.growth.power _,fun _ => pow_nonneg (hf.pos _) _⟩

lemma abs (hf : Continuous F) (hg : PolynomialGrowth F) : Major (fun t => |F t|) := by
  obtain ⟨C,hC,n,hn⟩ := hg
  exact ⟨hf.abs,⟨C,hC,n,fun t => by rw [abs_abs]; exact hn _⟩,fun _ => abs_nonneg _⟩

lemma coord : Major (fun t => |t|) := abs continuous_id PolynomialGrowth.identity

lemma density_abs (hv : Calibrated v) : Major (fun t => |density v t|) :=
  abs (density_cont hv) (density_growth hv)

def cost (v : Normal) (F : Line) := ∫ t, F t * v.φ t ^ 2

lemma nonneg (hf : Major F) (v : Normal) : 0 ≤ cost v F :=
  integral_nonneg fun _ => mul_nonneg (hf.pos _) (sq_nonneg _)

lemma int (hf : Major F) (hv : Calibrated v) : Integrable (fun t => F t * v.φ t ^ 2) :=
  ((hv.tail.value.pow (by decide : 0 < 2)).swap hf.growth).int
    (hf.cont.mul (hv.smooth.continuous.pow _))

lemma estimate (hf : Major F) (hv : Calibrated v)
    (hG : ∀ t, |G t| ≤ a * F t) :
    |∫ t, G t * v.φ t ^ 2| ≤ a * cost v F := by
  rw [cost,← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((hf.int hv).const_mul a)
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (v.φ t)),← mul_assoc a]
  exact mul_le_mul_of_nonneg_right (hG t) (sq_nonneg _)

end Major


end Corner.Velocity
