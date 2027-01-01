module
public import Resonant.Response.Point

@[expose] public noncomputable section
namespace Corner.Response
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Folds Away Isolate RankOne
open scoped RealInnerProductSpace
variable {N : ℕ} {B : Base N} {σ : Bool} {ι : Type} {R : Regime ι} {w ξ : X B}
  {a b c : ℝ}


namespace Point
variable {p : Point B}

lemma main_product (p : Point B) (w ξ : X B) :
    p.main w * p.main ξ = (p.x w * p.x ξ) • (p.v*p.v) := by
  rw [main,main,smul_mul_assoc,mul_smul_comm,smul_smul]

lemma main_square (p : Point B) (w : X B) :
    p.main w ^ 2 = (p.x w)^2 • (p.v*p.v) := by
  rw [sq,sq,p.main_product]

lemma quadratic_eq (p : Point B) (w : X B) :
    p.quadratic w = p.rest w * (p.y w + p.main w) := by
  rw [quadratic,rest,sq_sub_sq,mul_comm]

lemma mixed_eq (p : Point B) (w ξ : X B) :
    p.mixed w ξ = p.rest w * ξ + p.main w * (ξ-p.main ξ) := by
  rw [mixed,rest,sub_mul,mul_sub]
  abel

lemma rest_eq (h : p.equation σ w) :
    p.rest w + p.T (p.rest w * (p.y w + p.main w)) =
      -p.T (p.E - p.P * p.q + p.main w ^ 2) - p.q := by
  rw [← p.quadratic_eq,quadratic,map_sub]
  have hi : w - p.main w = -p.T (p.E - p.P * p.q + p.y w ^ 2) := h.state
  rw [rest,y,sub_right_comm,hi,map_add,map_add,y]
  abel

lemma scalar_eq (h : p.equation σ w) :
    p.b * p.x w + p.mass * (p.x w)^2 - p.δ*p.effect =
    -(pair B p.v p.E + pair B p.v (p.quadratic w)) := by
  have hi : p.b * p.x w + pair B p.v (p.E - p.P*p.q + p.y w ^ 2) = 0 := h.scalar
  rw [map_add,map_sub,q,mul_smul_comm,map_smul,smul_eq_mul] at hi
  rw [quadratic,map_sub,main_square,map_smul,smul_eq_mul,effect,mass,moment]
  linarith only [hi]

lemma null_eq (h : p.null w ξ) :
    p.b * p.x ξ + 2 * p.mass * p.x w * p.x ξ = -2 * pair B p.v (p.mixed w ξ) := by
  have hi := h.2.2
  rw [map_smul,smul_eq_mul] at hi
  rw [mixed,map_sub,main_product,map_smul,smul_eq_mul,mass,moment]
  linarith only [hi]

lemma positive_eq (h : p.equation true w) (hk : p.null w ξ) (hs : p.Signs true) :
    p.x ξ =
      p.x ξ * (p.scale w * (pair B p.v p.E + pair B p.v (p.quadratic w))) -
      2*(p.scale w * p.x w * pair B p.v (p.mixed w ξ)) := by
  have hp : 0 < p.effect := hs.direction
  rw [scale]
  have hz := (hs.positive w).ne'
  field_simp
  rw [energy,abs_of_pos hp]
  linear_combination -p.x ξ * scalar_eq h + p.x w * null_eq hk

lemma negative_eq (h : p.equation false w) (hs : p.Signs false) :
    1 = -(p.scale w * (pair B p.v p.E + pair B p.v (p.quadratic w))) -
      p.scale w * p.b * p.x w := by
  have hp : p.effect < 0 := hs.direction
  rw [scale]
  have hz := (hs.positive w).ne'
  field_simp
  rw [energy,abs_of_neg hp]
  linarith only [scalar_eq h]
end Point

end Corner.Response
