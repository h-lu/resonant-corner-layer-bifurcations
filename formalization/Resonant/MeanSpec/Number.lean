module
public import Resonant.MeanSpec.Jets

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}
variable (H : Trial R v B S D Λ a δ P F)
include H
open Counting in
lemma Trial.population :
    ∃ D > 0, ∀ᶠ i in R.l, ∀ n, Count B.d (R.h i) (field B P F i) (Iic 1) n →
      (n:ℝ) ≤ D * R.h i ^ (-((N-1 : ℕ) : ℝ)) := by
  have hd := B.ok
  obtain ⟨c,hc,C,hC,hb⟩ := H.lower
  obtain ⟨A,hA,ha,r,hr,hl⟩ := local_parameters hc hC
  obtain ⟨K,hK,ht⟩ := inside hd hA hr
  have hv := Outside.omega_pos N
  refine ⟨8*K/(r^N*omega N),by positivity,?_⟩
  filter_upwards [hb,R.down.eventually ht] with i hs hm n hn
  let h := R.h i
  have s := hs.1
  have hi := (size_le s hn ha hr hl hm.2.1 hm.2.2).trans
    (mul_le_mul_of_nonneg_left hm.1 (by norm_num))
  have hp : 0 < h := s.pos
  change _ ≤ _ * h ^ _
  rw [Real.rpow_neg hp.le,Real.rpow_natCast]
  apply le_of_mul_le_mul_right _ (show 0 < (r*h)^N * omega N by positivity)
  refine hi.trans_eq ?_
  rw [mul_pow,show h^N = h^(N-1)*h by
    rw [← pow_succ,Nat.sub_add_cancel hd.nontrivialDim]]
  field_simp
  rfl


lemma Trial.number :
    ∀ᶠ i in R.l, ∀ A : Resolution B (R.h i) (field B P F i),
      ∀ j, A.val j ≤ a → 2*((j:ℝ)+1)*R.h i ^ width N < 1 := by
  obtain ⟨C,hC,h⟩ := H.population
  have ht : Tendsto (fun i => 2*C*R.h i) R.l (𝓝 0) :=
    by simpa using R.zero.const_mul (2*C)
  filter_upwards [h,ht.eventually (Iio_mem_nhds zero_lt_one)] with i hi hl A j hj
  have hv : A.val j ≤ 1 := hj.trans (H.setup.small.trans (by norm_num))
  obtain ⟨_,m,n,_,hc,_,hn⟩ := order A j
  have hcount := A.count (bddAbove_Iic (a := (1:ℝ)))
  have hle : (j:ℝ) + 1 ≤ C * R.h i ^ (-((N-1 : ℕ) : ℝ)) := by
    refine le_trans ?_ (hi _ hcount)
    exact_mod_cast hn.trans (count_mono (Iic_subset_Iic.mpr hv) hc hcount)
  have hp := A.pos
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle
    (by norm_num : 0 ≤ (2:ℝ))) (by positivity : 0 ≤ R.h i ^ width N)) ?_
  rw [← mul_assoc,mul_assoc (2*C),← Real.rpow_add hp,width,neg_add_cancel_left,Real.rpow_one]
  exact hl



end Corner.MeanSpec
