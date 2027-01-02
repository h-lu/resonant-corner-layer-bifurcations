module
public import Resonant.Cluster.Distance
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
def ratio (h t : ℝ) := t^2 * (h^2)⁻¹
def perturb (β : Weight B) (h : ℝ) (u : X B) (t : ℝ) (w : X B) :=
  h^2 • (β.square * (pot (t^3) w - pot (h^3) u))

/-- Change of h acts by a positive rescaling and a multiplication operator.
This identity is on the actual Neumann domain. -/
def Transport (β : Weight B) (h : ℝ) (u : X B) (t : ℝ) (w q : X B) (r : ℝ) :=
  ∀ v p, Acts h u v (β.density*p) ↔ Acts t w v (β.density*(r • (p + q*v)))

lemma transport (β : Weight B) (hh : 0 < h) (ht : 0 < t) (u w : X B) :
    Transport β h u t w (perturb β h u t w) (ratio h t) := by
  intro v p
  rw [← weighted_forced β hh,← weighted_forced β ht,ratio,mul_smul_comm,← smul_smul,inv_smul_smul₀ (sq_pos_of_pos ht).ne',mul_add,smul_add,perturb,
    smul_mul_assoc,mul_smul_comm]
  rw [mul_assoc β.square,β.cancel',inv_smul_smul₀ (sq_pos_of_pos hh).ne']
  rw [Forced,Forced]
  have he (p q : X B) (u v : X B) :
      (1-p)*u + v = (1-q)*u + (v+(q-p)*u) := by ring
  rw [he (pot (h^3) u) (pot (t^3) w)]

lemma Transport.eigen (E : Transport β h u t w q r) (hr : 0 < r)
    (he : Acts t w v (β.density*(μ • v))) :
    Acts h u v (β.density*((μ / r) • v - q*v)) := by
  rw [E,sub_add_cancel,smul_smul,mul_div_cancel₀ _ hr.ne']
  exact he

lemma Gap.exclude (G : Gap β h u T D 0 a) {T' : Frame B k}
    (E : Transport β h u t w q r) (hr : 3/4 ≤ r)
    (hq : ‖q‖ ≤ a/8) (hd : ‖includeX β‖ * ‖T-T'‖ ≤ 1/8)
    (hz : get β k T' v = 0) (he : Acts t w v (β.density*(μ • v)))
    (hm : |μ| ≤ a/2) : v = 0 := by
  have hp : 0 < r := by linarith
  have ha := G.margin
  have hx : |μ / r| ≤ (2/3) * a := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    nlinarith
  have hb := G.control hd hz (E.eigen hp he)
  rw [map_sub,map_smul] at hb
  have hl := hb.trans (norm_sub_le ..)
  rw [norm_smul,Real.norm_eq_abs] at hl
  by_contra hn
  have hv := include_pos β hn
  have hh := hl.trans (add_le_add (mul_le_mul_of_nonneg_right hx hv.le)
    ((include_mul β q v).trans (mul_le_mul_of_nonneg_right hq hv.le)))
  linarith only [hh,mul_pos ha hv]


end Corner.Cluster
