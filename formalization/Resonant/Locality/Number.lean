module
public import Resonant.Locality.Trace
public import Resonant.Counting.Population
public import Resonant.RankOne.Perturb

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


lemma order (A : Resolution B h u) (i : ℕ) : Ordered B.d h u (i+1) (A.val i) :=
  A.spec.ordered A.modes (A.spec.ortho_fields A.rep) i

lemma base_sample (A : Resolution B h u) : A.base = sample B u :=
  (sample_of (classical_cont A.reg) A.base_eq).symm

lemma move_small (A : Resolution B h u) (A' : Resolution B h w)
    (he : ‖sample B w - sample B u‖ ≤ h/4) (i : ℕ) :
    |A'.val i - A.val i| ≤ 1/2 := by
  have hp := A.pos
  let z := h⁻¹ • (A'.base - A.base)
  have ht : A'.base = A.base + h • z := by simp [z,smul_inv_smul₀ hp.ne']
  refine (RankOne.lifted_distance ht i).trans ?_
  rw [show z = _ • _ from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
    base_sample A',base_sample A]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (inv_pos.mpr hp).le)
    (by norm_num : 0 ≤ (2:ℝ))).trans_eq ?_
  field_simp
  ring

def width (N : ℕ) : ℝ := ((N-1 : ℕ) : ℝ)+1

lemma width_pos (N : ℕ) : 0 < width N := by unfold width; positivity

lemma Site.number (P : Site v B D U F S a) (hS : Along R S) (ha : a ≤ 1/2) :
    ∀ᶠ i in R.l, ∀ A : Resolution B (R.h i) (F (R.h i)),
      ∀ j, A.val j ≤ a → 2*((j:ℝ)+1)*R.h i ^ width N < 1 := by
  obtain ⟨C,hC,h⟩ := Counting.population B.ok P.ref.1 P.ref.2.2.1
  have ht : Tendsto (fun i => 2*C*R.h i) R.l (𝓝 0) :=
    by simpa using R.zero.const_mul (2*C)
  filter_upwards [R.down.eventually (Zoom.smoothN P.ref.1),R.down.eventually h,
    (P.close hS).small 1,ht.eventually (Iio_mem_nhds zero_lt_one)] with i hu hi he hl A j hj
  obtain ⟨A₀⟩ := resolution B A.pos hu.1
  rw [Real.rpow_one] at he
  have hh := move_small A₀ A he.le j
  have hv : A₀.val j ≤ 1 := by linarith [(abs_le.mp hh).1]
  obtain ⟨_,m,n,_,hc,_,hn⟩ := order A₀ j
  have hcount := A₀.count (bddAbove_Iic (a := (1:ℝ)))
  have hle : (j:ℝ) + 1 ≤ C * R.h i ^ (-((N-1 : ℕ) : ℝ)) := by
    refine le_trans ?_ (hi _ hcount)
    exact_mod_cast hn.trans (count_mono (Iic_subset_Iic.mpr hv) hc hcount)
  have hp := A.pos
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle
    (by norm_num : 0 ≤ (2:ℝ))) (by positivity : 0 ≤ R.h i ^ width N)) ?_
  rw [← mul_assoc,mul_assoc (2*C),← Real.rpow_add hp,width,neg_add_cancel_left,Real.rpow_one]
  exact hl

end Corner.Locality
