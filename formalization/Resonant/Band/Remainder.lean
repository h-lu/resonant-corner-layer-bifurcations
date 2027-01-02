module
public import Resonant.Band.Uniform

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


lemma a_bound (H : Strip.Frame M) :
    (fun q => M.a q.p.2) =O[limit] fun _ => (1:ℝ) := by
  have ha : Smooth (fun p => M.a p.2) := ⟨fun _ => H.per,Eventually.of_forall fun _ _ =>
    (H.sm.comp contDiff_snd).contDiffAt⟩
  exact ha.bounded

lemma tube_of_diff (H : Strip.Frame M)
    (hd : (fun q => pot M q.h q.p - 2*(v.lower q.p.1 / M.a q.p.2 ^ 2)) =O[limit] T) :
    Tube v M := by
  have hb := a_bound H
  refine ((hb.mul hb).mul hd).congr ?_ ?_
  · intro q
    unfold scaled main
    have hp := (H.pos q.p.2).ne'
    field_simp
  · intro q
    rw [one_mul,one_mul]

lemma series {a : ℕ → ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (ha : ∀ j : ℕ, |a j| ≤ (1/2:ℝ)^(j+1) * h^(((j:ℝ)+1)/2)) :
    |(∑' j, a j) - a 0| ≤ 2*h := by
  have ht : ∀ j, ‖a (j+1)‖ ≤ (1/2:ℝ)^j * h := by
    intro j
    refine (ha _).trans (mul_le_mul
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) ?_ (by positivity) (by positivity))
    nth_rw 2 [← Real.rpow_one h]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh' (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right h
  have hd := Summable.of_norm_bounded hs ht
  have hs' : Summable a := (summable_nat_add_iff 1).mp hd
  rw [hs'.tsum_eq_zero_add,add_sub_cancel_left]
  refine (tsum_of_norm_bounded hs.hasSum ht).trans_eq ?_
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring


end Corner.Band
