module
public import Resonant.Away.Reference
public import Resonant.Away.Gap
public import Resonant.Away.Average

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Up
variable {ι : Type} {R : Regime ι} {n k : ℕ} {b : Bool} {B : Base N}
    {u v w f g : ι → X B} {c : ι → ℝ}
open Reduce
variable {U : Family N} {D' : Set (E N)} {a L' : ℝ} {V₀ : Normal}


lemma Cost.embedded (hf : Cost R true f)
    (he : ∀ᶠ i in R.l, R.h i ^ L' * ‖emb B (w i)‖ ≤ 2 * ‖emb B (f i)‖) :
    Cost R true (fun i => emb B (w i)) := by
  have h := ((hf.clm (emb B)).smul (Cost.const R (2:ℝ))).smul (Cost.power R (-L'))
  refine Cost.of_le h ?_
  filter_upwards [R.pos,he] with i hi hi'
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hi.le _),
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_neg hi.le,
    le_inv_mul_iff₀ (Real.rpow_pos_of_pos hi _)]
  exact hi'

lemma Regime.four (R : Regime ι) :
    Tendsto (fun i => R.h i ^ 4) R.l (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, R.pos.mono fun _ hi => pow_pos hi _⟩
  simpa using R.zero.pow 4

lemma Cost.absorb (hf : Cost R true f) (hw : Cost R true (fun i => emb B (w i)))
    (he : ∀ᶠ i in R.l, ∃ v : X B, R.h i ^ 3 • w i = S B v ∧
      ‖v‖ ≤ C * ‖w i‖ + ‖f i‖) : Cost R true w := by
  obtain ⟨K,hK,hb⟩ := s_estimate B
  have hs : Tendsto (fun i => K*C*(R.h i)) R.l (𝓝 0) := by
    simpa using R.zero.const_mul (K*C)
  have hc := (hf.smul (Cost.const R K))
  have hq := (hw.smul (Cost.power R (-(↑(4*N):ℝ)))).smul
    (Cost.const R (Real.sqrt (omega N))⁻¹)
  have ho := Real.sqrt_pos.mpr (Outside.omega_pos N)
  refine Cost.of_le ((Rate.const R (show (0:ℝ) ≤ 2 by norm_num)).prod
    (Rate.add hc hq) (Eventually.of_forall fun i => add_nonneg (norm_nonneg _) (norm_nonneg _))) ?_
  filter_upwards [R.four.eventually hb,he,R.scale,hs.eventually
    (Iic_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i h₁ h₂ h₃ h₄
  obtain ⟨v,he',hv⟩ := h₂
  obtain ⟨hi,hl⟩ := h₃
  change K*C*R.h i ≤ 1/2 at h₄
  have hp := pow_pos hi 3
  have ht := h₁ v
  rw [← he',map_smul,norm_smul,norm_smul,Real.norm_of_nonneg hp.le,
    show K*R.h i^4 = R.h i^3*(K*R.h i) by ring,mul_assoc,mul_div_assoc,← mul_add] at ht
  have hu := (le_of_mul_le_mul_left ht hp).trans (add_le_add
    (mul_le_mul_of_nonneg_left hv (by positivity)) le_rfl)
  rw [norm_smul,Real.norm_of_nonneg hK.le,norm_smul,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ho.le),Real.norm_of_nonneg (Real.rpow_nonneg hi.le _),
    Real.rpow_neg hi.le,Real.rpow_natCast,pow_mul]
  rw [div_eq_mul_inv,mul_inv_rev] at hu
  linarith only [hu,mul_le_mul_of_nonneg_right h₄ (norm_nonneg (w i)),
    mul_le_mul_of_nonneg_right hl (mul_nonneg hK.le (norm_nonneg (f i)))]


lemma Cost.small (hw : Cost R true w) (L : ℝ) :
    ∀ᶠ i in R.l, ‖w i‖ < R.h i ^ L / 4 := by
  filter_upwards [hw (L+1),R.pos,R.zero.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/4 by norm_num))] with i hi hp ht
  refine hi.trans_lt ?_
  rw [Real.rpow_add_one hp.ne',div_eq_mul_one_div]
  exact mul_lt_mul_of_pos_left ht (by positivity)

lemma clip_force {z v p : X B} (ha : 0 < a) (hl : a ≤ 1) (hh : 0 < h) (hs : h ≤ 1)
    (hz : ‖V (h^3) z‖ ≤ C) :
    ‖V (h^3) z*v + h • (-(p + nonlinear ha v))‖ ≤ (C+1)*‖v‖ + ‖p‖ := by
  have hv := nonlinear_lip ha v 0
  rw [nonlinear_zero,sub_zero,sub_zero] at hv
  have hl' := hv.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hh.le,norm_neg,add_mul,one_mul,
    add_assoc _ ‖v‖,add_comm ‖v‖]
  exact add_le_add ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))
    ((mul_le_of_le_one_left (norm_nonneg _) hs).trans
      ((norm_add_le ..).trans (add_le_add le_rfl hl')))

def Clipped (h L : ℝ) (z p v : X B) :=
  ∃ ha : 0 < h ^ L, Acts h z v (-(p + nonlinear ha v)) ∧
    h ^ L * ‖emb B v‖ ≤ 2 * ‖emb B p‖

lemma unclip (hL : 0 < L') (hw : Weights B.d U) (hu : ∀ᶠ i in R.l, Realizes B (U (R.h i)) (u i))
    (hf : Cost R true f) (hc : ∀ᶠ i in R.l, Clipped (R.h i) L' (u i) (f i) (w i)) :
    Cost R true w ∧ ∀ᶠ i in R.l, Acts (R.h i) (u i) (w i) (-(f i + w i^2)) := by
  obtain ⟨C,_,he⟩ := bounded_reference B hw
  have hh := hf.embedded (w := w) (L' := L') (hc.mono fun i hi => hi.choose_spec.2)
  have h0 : Cost R true w := by
    apply hf.absorb (C := C+1) hh
    filter_upwards [R.down.eventually he,R.scale,hu,hc] with i hi hp hui hci
    obtain ⟨ha,heq,_⟩ := hci
    exact ⟨_,Acts.iff_eq.mp heq,clip_force ha (Real.rpow_le_one hp.1.le hp.2 hL.le)
      hp.1 hp.2 (hi (u i) hui).2⟩
  refine ⟨h0,?_⟩
  filter_upwards [hc,h0.small L'] with i hi hs
  obtain ⟨ha,he',_⟩ := hi
  rwa [nonlinear_eq ha hs] at he'

end Corner.Away
