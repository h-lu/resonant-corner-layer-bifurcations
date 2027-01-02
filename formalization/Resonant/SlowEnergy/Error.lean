module
public import Resonant.SlowEnergy.Iterate

@[expose] public noncomputable section
namespace Corner.SlowEnergy
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}
open Strip
open Rungs (Ground weight_nn)
open Words (cell comm slope)
variable {I J : Axis} {F G : Strip.Field} {q s D : ℝ} {p : Plane}

def Thin (S : Scale) (M : Cylinder) (h : ℝ) (n : ℕ) :=
  ∀ k ≤ n, ∀ i j p, |delta k (Strip.correction S M h i j) p| ≤
    GroundForm.scale h (root h^9) i j

def price (M : Cylinder) := 9 * Rungs.constant M ^ 2

lemma price_nn (M : Cylinder) : 0 ≤ price M := by unfold price; positivity

lemma cell_bound (hm : ModelSmooth M) (hh : 0 < h) (hc : 0 ≤ c)
    (hF : Slab h F) (h₀ : ∀ p, |F p| ≤ GroundForm.scale h c I J)
    (hw : rapidWave w) (hu : rapidWave u) :
    ‖cell F I J w u‖ ≤ c * Rungs.constant M^2 * size S M h u * size S M h w := by
  let x := Meridian.lift S hw
  let y := Meridian.lift S hu
  have he : cell F I J w u = ⟪x,entry S F I J y⟫_ℂ / (period:ℂ) := by
    rw [entry_pair,cell,Words.part,Words.part,
      (slot_rep (lifted S hw) I).bracket_eq (hF.good.rep (slot_rep (lifted S hu) J))]
  rw [he,norm_div,Complex.norm_real,Real.norm_of_nonneg Meridian.positive.le,
    size_eq _ _ _ hu,size_eq _ _ _ hw,← mul_div_assoc (c * Rungs.constant M^2),div_mul_div_comm,
    Real.mul_self_sqrt Meridian.positive.le]
  exact div_le_div_of_nonneg_right (GroundForm.general hm hh.le hc le_rfl hF.good h₀ x y)
    Meridian.positive.le

lemma Thin.change_bound (H : Thin S M h n) (hk : k ≤ n) (hm : ModelSmooth M)
    (hd : Strip.Valid M h) (hw : rapidWave w) (hu : rapidWave u) :
    ‖change S M h k w u‖ ≤ price M * root h^9 * size S M h u * size S M h w := by
  have he (i j : Axis) := cell_bound (S := S) hm hd.hp
    (pow_nonneg (root_pos hd.hp).le _) (slab (hd.corrected S i j) k) (H k hk i j) hw hu
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => he i j)))).trans
  simp only [Finset.sum_const,Finset.card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,price]
  norm_num
  exact le_of_eq (by ring)

end Corner.SlowEnergy
