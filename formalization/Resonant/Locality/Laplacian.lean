module
public import Resonant.Locality.Transfer

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


open RankOne

lemma lap_norm (f : Field N) (x : E N) :
    |Lap f x| ≤ N * ‖iteratedFDeriv ℝ 2 f x‖ := by
  let E₀ := EuclideanSpace.basisFun (Fin N) ℝ
  rw [← Real.norm_eq_abs,Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ E₀]
  refine (norm_sum_le ..).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ‖iteratedFDeriv ℝ 2 f x‖ fun i _ => ?_).trans_eq
    (by simp)
  have he := (iteratedFDeriv ℝ 2 f x).le_opNorm (fun _ => E₀ i)
  rw [show ![E₀ i,E₀ i] = fun _ => E₀ i by ext j; fin_cases j <;> rfl]
  simpa using he

lemma RegularSet.laplacian (h : RegularSet B R Y) (h₀ : Cost R true (fun i => sample B (Y i)))
    (hT : T ⊆ B.d.Ω) : Cost (onSet R T) true (eval (Lap ∘ Y)) := by
  have ht : Tendsto (fun i => N*R.h i) R.l (𝓝 0) :=
    by simpa using R.zero.const_mul (N:ℝ)
  intro K
  apply on_iff.mpr
  filter_upwards [h.flat h₀ 2 (K+1),R.pos,ht.eventually (Iic_mem_nhds zero_lt_one)] with i hi hp he x hx
  refine (lap_norm (Y i) x).trans ((mul_le_mul_of_nonneg_left (hi _ (hT hx))
    (Nat.cast_nonneg N)).trans ?_)
  rw [Real.rpow_add_one hp.ne',mul_left_comm]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) he

def defect (d : Data N) (F : Family N) (h b : ℝ) (g : Field N) := P d h (F h) g - b • g

lemma defect_eq (d : Data N) (F : Family N) (hh : 0 < h) (b : ℝ) (g : Field N) (x : E N) :
    defect d F h b g x = (Z d F h x - b)*g x - h^2 * Lap g x := by
  rw [defect,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Z,P,Lin]
  field_simp
  ring

lemma Wave.lost_defect (M : Wave R v B D U F S a α Y) (hf : SliceCut B.d D b c f)
    (hT : T ⊆ B.d.Ω) : Cost (onSet R T) true
      (eval (fun i => defect B.d F (R.h i) (α i) ((1-f)*Y i))) := by
  have hs := M.reg.mul (f := 1-f) (fun _ _ => contDiffAt_const.sub hf.reg.contDiffAt)
  have hb : T ⊆ B.d.closed := hT.trans subset_closure
  have hp := point_cost hb (Y := fun i => (1-f)*Y i)
    (hs.cont.mono fun _ hi => read_sample B hi) (M.loss hf)
  have hc := (M.site.z_cost M.along hb).sub
    (pull M.value (S := onSet R T) (on_fst R T) (fun _ => rfl))
  have he := (hs.laplacian (M.loss hf) hT).mul_left (Cost.pow (onSet R T) 2)
  exact ((hp.mul_left hc).sub he).congr
    ((onSet R T).pos.mono fun p hi => defect_eq _ _ hi _ _ _)

end Corner.Locality
