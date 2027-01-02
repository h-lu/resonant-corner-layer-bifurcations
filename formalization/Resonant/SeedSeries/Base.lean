module
public import Resonant.SeedSeries.Patch

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z F G : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}
open NormalODE
variable {ρ : Field N}
variable {D : Built v (0 : Field N) R} {B : Built v (seed N k I χ) U}
  {H : Built v p U}

lemma zero_lap : Lap (0 : Field N) = 0 := by
  simp [Lap,show (0 : Field N) = fun _ => 0 from rfl,InnerProductSpace.laplacian_const]

lemma base (hN : 2 ≤ N) (hv : Calibrated v) (ho : Patch O)
    (D : Built v (0 : Field N) R) (hs : O ⊆ RefBuild.region D.B.T) (j : ℕ) :
    Span O (Rot O) (D.W j) := by
  obtain ⟨J⟩ := retract hv
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      have hp := Rot.const O 1
      refine (Span.atom hp.smooth hp (lower_reg hN D)).congr fun x hx => ?_
      rw [w_zero D (geometry hN) hs hx,tensor,one_smul]
    | succ j =>
      refine lift_actual J (w_admits D hs _) (w_step D (geometry hN) hs ho j) ?_
      have hc : Span O (Rot O) (RefBuild.cross D.W j) := by
        apply Span.sum
        intro i hi
        have ht := Finset.mem_range.mp hi
        exact (ih (i+1) (by omega)).mul (ih (j-i) (by omega)) fun _ _ hp hq => hp.mul hq
      apply Span.sub _ hc
      apply Span.add ((ih j (by omega)).mixed_rot ho)
      split
      · rw [zero_lap,show coeff (0 : Field N) = 0 by rfl]
        exact .zero
      · exact (ih (j-1) (by omega)).slow_rot ho

def delta (B : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R) : Coeff N :=
  fun j => B.W j - D.W j

lemma Setup.reg (h : Setup B D O) (j : ℕ) : Reg O (delta B D j) :=
  (w_reg B h.small j).sub (w_reg D h.base j)

lemma Setup.admits (h : Setup B D O) (j : ℕ) (x : E N) (hx : x ∈ O) :
    Admissible (delta B D j x) :=
  (w_admits B h.small j x hx).sub (w_admits D h.base j x hx)

lemma Setup.zero (h : Setup B D O) (hN : 2 ≤ N) (hk : SeedOK v N k I χ) :
    EqOn (delta B D 0) 0 O := by
  intro x hx
  rw [delta,Pi.sub_apply,w_zero B (seed_geometry hN hk) h.small hx,
    w_zero D (geometry hN) h.base hx,sub_self]
  rfl

lemma Setup.equation (h : Setup B D O) (hN : 2 ≤ N) (hk : SeedOK v N k I χ) (j : ℕ) :
    EqOn (applyA v (delta B D (j+1)))
      (RefBuild.source rho (Lap (seed N k I χ)) B.W j -
        RefBuild.source rho (Lap 0) D.W j) O := by
  intro x hx
  rw [Pi.sub_apply,← w_step B (seed_geometry hN hk) h.small h.toPatch j hx,
    ← w_step D (geometry hN) h.base h.toPatch j hx]
  exact funext fun s => A_sub _ ((w_admits B h.small _ x hx).reg.of_le (by simp))
    ((w_admits D h.base _ x hx).reg.of_le (by simp)) s

end Corner.SeedSeries
