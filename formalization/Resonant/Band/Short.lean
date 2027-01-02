module
public import Resonant.Band.Torus

@[expose] public noncomputable section
namespace Corner.Band
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Strip Trial
variable {F G : Strip.Field} {I J₀ : Axis} {p₀ : Plane}
open Asymptotics FlatForm
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]


def stretch (M : Cylinder) (q : Point) := M.a q.p.2 * q.p.1

lemma stretched (H : Strip.Frame M) :
    (fun q => 1+stretch M q^2) =O[limit] fun q => W q ^2 := by
  have hz : (fun q => q.p.1) =O[limit] W := isBigO_of_le limit fun q => (zW q).trans (le_abs_self _)
  have hs : stretch M =O[limit] W :=
    ((a_bound H).mul hz).congr_right (fun q => one_mul _)
  have ho : (fun _ => (1:ℝ)) =O[limit] fun q => W q ^ 2 := by
    apply isBigO_of_le
    intro q
    rw [norm_one]
    exact (one_le_pow₀ (one_W q)).trans (le_abs_self _)
  simpa only [pow_two] using ho.add ((hs.mul hs).congr_right (g₂ := fun q => W q ^ 2)
    (fun q => (pow_two _).symm))

lemma fit (H : Strip.Frame M) :
    ∀ᶠ q in limit, |q.h * stretch M q| ≤ Real.sqrt q.h := by
  have ht : (fun q => q.h * (1+stretch M q^2)) =O[limit] T :=
    (isBigO_refl Point.h limit).mul (stretched H)
  filter_upwards [pos,(ht.trans_tendsto t0).eventually (ge_mem_nhds zero_lt_one)] with q hp he
  rw [Real.le_sqrt (abs_nonneg _) hp.le,sq_abs,mul_pow,pow_two q.h,mul_assoc]
  exact mul_le_of_le_one_right hp.le ((mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) hp.le).trans he)

lemma leading {κ z : ℝ} (hκ : 0 < κ) :
    κ ^ (2 / 3 : ℝ) * v.lower (κ ^ (1 / 3 : ℝ) * (κ ^ (-1 / 3 : ℝ) * z)) =
      v.lower z / (κ ^ (-1 / 3 : ℝ))^2 := by
  rw [← mul_assoc,← Real.rpow_add hκ,show (1:ℝ)/3 + -1/3 = 0 by norm_num,
    Real.rpow_zero,one_mul,div_eq_mul_inv (v.lower z),← Real.rpow_mul_natCast hκ.le,← Real.rpow_neg hκ.le]
  push_cast
  rw [show -(-1 / 3 * (2:ℝ)) = 2 / 3 by norm_num,mul_comm]


end Corner.Band
