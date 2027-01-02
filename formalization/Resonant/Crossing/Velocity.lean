module
public import Resonant.Crossing.Fixed

@[expose] public noncomputable section
namespace Corner.Crossing
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce
variable {B : Base N} {f g φ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V : ℝ → X B}

variable {L : Ultrafilter ℝ} {A : ℝ → X B} {g₀ : Line}

lemma fixed_cluster (hA : Tendsto A L (𝓝 p)) (hg : Tendsto g₀ L (𝓝 a))
    (hw : ∀ᶠ t in L, ‖V t‖ = 1 ∧ Fixed (A t) (g₀ t) (V t)) :
    ∃ v : X B, Tendsto V L (𝓝 v) ∧ v ≠ 0 ∧ Fixed p a v := by
  have hb := ((tendsto_const_nhds (x := (1 : X B))).sub hA).norm.add hg.norm
  let r := ‖1-p‖+‖a‖+1
  have hm : ∀ᶠ t in L, V t ∈ closure (S B '' closedBall 0 r) := by
    filter_upwards [hw,hb.eventually (gt_mem_nhds
      (show ‖1-p‖+‖a‖ < r from lt_add_one _))] with t ht h
    refine subset_closure ⟨_,?_,ht.2⟩
    rw [mem_closedBall,dist_zero_right]
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le (1 - A t) (V t)) (norm_smul_le (g₀ t) (V t))).trans ?_)
    rw [ht.1,mul_one,mul_one]
    exact le_of_lt h
  have hc := (S_compact B).isCompact_closure_image_closedBall r
  obtain ⟨v,_,ht⟩ := hc.ultrafilter_le_nhds (L.map V) (le_principal_iff.mpr hm)
  have hv : Tendsto V L (𝓝 v) := ht
  refine ⟨v,hv,?_,?_⟩
  · have he := tendsto_nhds_unique hv.norm
      (tendsto_const_nhds.congr' (hw.mono fun _ h => h.1.symm))
    exact norm_eq_zero.not.mp (by rw [he]; norm_num)
  have hs := (S B).continuous.continuousAt.tendsto.comp
    ((((tendsto_const_nhds (x := (1 : X B))).sub hA).mul hv).add (hg.smul hv))
  exact tendsto_nhds_unique (hs.congr' (hw.mono fun _ h => h.2)) hv

lemma slope_identity (hA : HasDerivAt A p h) (hg : HasDerivAt g₀ a h)
    (hw : ∀ᶠ t in 𝓝 h, ∃ w, ‖w‖ = 1 ∧ Fixed (A t) (g₀ t) w) :
    ∃ v : X B, Fixed (A h) (g₀ h) v ∧ pair B v v = 1 ∧ a = pair B v (p*v) := by
  let L := Ultrafilter.of (𝓝[≠] h)
  have hl : (L : Filter ℝ) ≤ 𝓝[≠] h := Ultrafilter.of_le _
  have hn := hl.trans nhdsWithin_le_nhds
  let V := fun t => if ht : ∃ w, ‖w‖ = 1 ∧ Fixed (A t) (g₀ t) w then ht.choose else 0
  have hv : ∀ᶠ t in 𝓝 h, ‖V t‖ = 1 ∧ Fixed (A t) (g₀ t) (V t) := by
    filter_upwards [hw] with t ht
    rw [show V t = ht.choose from dite_eq_left ht]
    exact ht.choose_spec
  obtain ⟨v,ht,h0,hf⟩ := fixed_cluster
    (hA.continuousAt.tendsto.mono_left hn) (hg.continuousAt.tendsto.mono_left hn)
    (hv.filter_mono hn)
  let w := v
  have hw := hf
  have hq : (fun t => slope g₀ h t * pair B w (V t)) =ᶠ[L]
      fun t => pair B w (slope A h t * V t) := by
    filter_upwards [hv.filter_mono hn] with t ht'
    rw [slope_def_module,slope_def_module,smul_mul_assoc,smul_mul_assoc,map_smul,
      (ht'.2.difference hw)]
  have hs := ((hasDerivAt_iff_tendsto_slope.mp hg).mono_left hl).mul
    (((pair B w).continuous.tendsto v).comp ht)
  have hk := (pair B w).continuous.continuousAt.tendsto.comp
    (((hasDerivAt_iff_tendsto_slope.mp hA).mono_left hl).mul ht)
  have hu := tendsto_nhds_unique (hs.congr' hq) hk
  change a * pair B v v = pair B v (p*v) at hu
  let r := Real.sqrt (pair B v v)
  have hr : 0 < r := Real.sqrt_pos.mpr (pair_pos h0)
  have he : r^2 = pair B v v := Real.sq_sqrt (pair_pos h0).le
  refine ⟨_,hf.smul r⁻¹,?_,?_⟩
  · rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← he]
    field_simp
  rw [mul_smul_comm,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← hu,← he]
  field_simp

end Corner.Crossing
