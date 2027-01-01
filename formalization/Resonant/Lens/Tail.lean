module
public import Resonant.Lens.Wall

@[expose] public noncomputable section
namespace Corner.Lens
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Gauge OuterPath
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}
variable {σ τ : ℝ} {U : Line} {P : Pool N} {D : Set (E N)} {n : ℤ}


/-- The extension agrees with the signed deficit even on a neighbourhood
of the origin. It is used only to bound the jets on the specified side. -/
def sideTail (σ : ℝ) (U : Line) : Line := fun s =>
  (U s-σ*s) * (1-NormalODE.step 0 (-σ*s))

lemma sideTail_reg (hu : Matched U) (σ : ℝ) : ContDiff ℝ ∞ (sideTail σ U) :=
  (hu.smooth.sub (contDiff_const.mul contDiff_id)).mul
    (contDiff_const.sub ((step_inf 0).comp (contDiff_const.mul contDiff_id)))

lemma sideTail_eq (U : Line) (hs : -1 ≤ σ*s) : sideTail σ U s = U s - σ*s := by
  rw [sideTail,step_low 0 (by linarith),sub_zero,mul_one]

lemma sideTail_both (hv : Calibrated v) (hu : Matched U) (hσ : Side σ)
    (O : Set X) (n : ℤ) : Both O n (fun _ => sideTail σ U) := by
  intro τ hτ
  by_cases he : τ = σ
  · subst τ
    refine tail_symbol O (sideTail_reg hu σ) hσ (hv.laws.2.2.2.1 U hu).2.2.2 ?_ n
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [sideTail_eq _ (by rw [hσ.twice]; linarith),hσ.twice,hσ.arg ht]
  have ht : -σ*τ = 1 := by rcases hσ with rfl|rfl <;> rcases hτ with rfl|rfl <;> norm_num at *
  have h0 : Tail 0 := by
    intro j _ _
    refine ⟨1,one_pos,1,one_pos,fun s _ => ?_⟩
    simp [Real.exp_nonneg]
  refine tail_symbol O (sideTail_reg hu σ) hτ h0 ?_ n
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t h
  rw [sideTail,← mul_assoc (-σ),ht,one_mul,step_high _ h,zpow_zero,sub_self,mul_zero]
  rfl

lemma tail_expr (P : Pool N) (hv : Calibrated v) (hu : Matched U) (hσ : Side σ)
    (n : ℤ) : Whorl.Expressed P n (Whorl.head N (sideTail σ U)) := by
  have hp : Positive (Ioi (0:ℝ)) id := ⟨fun _ _ => contDiffAt_id,fun _ hx => hx⟩
  have ht := ((sideTail_both hv hu hσ _ n).dilate isOpen_Ioi hp).by_coeff
    (p := fun x => id x ^ 2) (fun _ _ => contDiffAt_id.pow 2) isOpen_Ioi
  exact ⟨isOpen_Ioi,Whorl.Parameter.scale_pos P,ht,fun _ _ _ => rfl⟩

end Corner.Lens
