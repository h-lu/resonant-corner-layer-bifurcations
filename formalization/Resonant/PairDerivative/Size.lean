module
public import Resonant.PairBranches.Cover

@[expose] public noncomputable section
namespace Corner.PairDerivative
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open Away Isolate
variable {ι κ : Type} {R : Regime ι} {S : Regime κ} {f g q : ι → ℝ}
  {v₀ : ι → E k} {b₀ : Bool} {i₀ : κ → ι}
open SlowScale PairRegime
variable {u : ι → Item} {z : Item}
variable {ξ η : E 4} {X Y : ι → E 4} {v : Item}

def weight (z : Item) := 4096*(24*(|z.B|+|z.C|))

lemma energy_bound (z : Item) (h : ‖ξ‖ ≤ 1) :
    |PairCubic.energy z.D z.B z.C ξ| ≤ |z.B|+|z.C| := by
  have h₁ := (z.D.bound₁ ξ).trans h
  have h₂ := (z.D.bound₂ ξ).trans h
  unfold PairCubic.energy
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_div,abs_of_nonneg (by positivity : 0 ≤ (8:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (‖z.D.fst ξ‖^2)^2+(‖z.D.snd ξ‖^2)^2),abs_mul,
    abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_nonneg (sq_nonneg ‖z.D.fst ξ‖),abs_of_nonneg (sq_nonneg ‖z.D.snd ξ‖)]
  calc
    _ ≤ |z.B| / 8 * (((1:ℝ)^2)^2+(1^2)^2) + |z.C|/4*1^2*1^2 := by gcongr
    _ ≤ _ := by linarith [abs_nonneg z.B,abs_nonneg z.C]

lemma third (z : Item) (x : E 4) : ‖iteratedFDeriv ℝ 3 z.field x‖ ≤ weight z := by
  have hf := (PairCubic.smooth z.D z.B z.C).contDiffAt (x := 0)
  rw [Item.field,PairCubic.third,← PairCubic.gradient_eq,RadialJet.norm_gradient hf]
  refine Polarization.bound (by decide) (Polarization.invariant (hf.of_le (by simp)))
    (by positivity) (fun y hy => ?_)
  have hh := PairCubic.radial z.D z.B z.C y 4
  rw [Polarization.ray hf,ite_eq_left rfl,div_eq_iff (by positivity)] at hh
  change |iteratedFDeriv ℝ 4 _ 0 (fun _ => y)| ≤ _
  rw [hh,abs_mul]
  norm_num [Nat.factorial]
  linarith [energy_bound z hy]

lemma second_zero (z : Item) : iteratedFDeriv ℝ 2 z.field 0 = 0 := by
  have he := PairCubic.scales (PairCubic.regular z.D z.B z.C)
    (PairCubic.homogeneous z.D z.B z.C) 2 0 2
  rw [smul_zero] at he
  have hf := sub_eq_zero.mpr he
  rw [← sub_smul] at hf
  exact (smul_eq_zero.mp hf).resolve_left (by norm_num)

end Corner.PairDerivative
