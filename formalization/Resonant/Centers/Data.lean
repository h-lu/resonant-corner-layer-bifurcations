module
public import Resonant.Centers.Estimate

@[expose] public noncomputable section
namespace Corner.Centers
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s u t C A B ε δ ρ η : ℝ} {n m j i : ℕ}


lemma control (ha : 0 < v.a) (hw : Waves v M L ψ) :
    ∃ ε r B, Control v M L ε r B := by
  obtain ⟨_,_,c,hc,C,hC,ε,hε,p,hl,he,hs,_⟩ := hw
  let r := min c (v.a/4)
  let B := drift v M C
  have hr : 0 < r := lt_min hc (by positivity)
  have hB : 0 < B := drift_pos v M hC
  let u := min ε (min 1 (r/2/B))
  have hu : 0 < u := by unfold u; positivity
  have hsub : Ioo 0 u ⊆ Ioo 0 ε := Ioo_subset_Ioo le_rfl (min_le_left ..)
  have hsmall {h : ℝ} (hh : h ∈ Ioo 0 u) : h ∈ Ioc (0:ℝ) 1 ∧ B*h ≤ r/2 := by
    obtain ⟨_,h₁,h₂⟩ := lt_min_iff.mp hh.2 |>.imp_right lt_min_iff.mp
    exact ⟨⟨hh.1,h₁.le⟩,((lt_div_iff₀' hB).mp h₂).le⟩
  refine ⟨u,r,B,hu,hr,hB,?_,?_⟩
  · intro n m hm h hh hn s
    obtain ⟨ht,hb⟩ := hsmall hh
    apply error (he _ (hsub hh)).1 hC ht _ s
    refine ⟨hm,.inl ?_⟩
    rw [comparison]
    refine (abs_add_le ..).trans (le_trans (b := r) ?_ (min_le_left ..))
    rw [abs_mul,abs_of_pos hh.1,mul_comm h]
    have ht' : |avg (betaZero v M)| * h ≤ B*h :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hh.1.le
    linarith
  intro n m hm s
  refine ⟨(hl n m s).mono hsub,?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hs,ae_restrict_mem measurableSet_Ioo]
    with h hg hh hk
  exact rises_at hC (min_le_left ..) (min_le_right ..) (hsmall hh).1 (hsmall hh).2
    (he _ (hsub hh)).1 hm hk (fun hi => hg n m hi s)

lemma ref_energy (ha : 0 < v.a) (hx : 0 < reference v.a M.ρ n m) (a : ℝ) :
    energy v M n m (a*reference v.a M.ρ n m) = (a^2-1)*v.a := by
  have h : normFreq M.ρ n m ≠ 0 := by
    intro he
    simp [reference,he] at hx
  rw [energy,mul_assoc,reference,div_mul_cancel₀ _ h,mul_pow,Real.sq_sqrt ha.le]
  ring

lemma distance_small (ha : 0 < A) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ η ∈ Ioo (0:ℝ) 1, η ≤ δ ∧ 3*η*A < r/2 := by
  obtain ⟨u,hu,hu'⟩ := exists_between
    (show (0:ℝ) < min δ (min 1 (r/2/A/3)) by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu'
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  refine ⟨u,⟨hu,h₃⟩,h₁.le,?_⟩
  rw [lt_div_iff₀' (by norm_num : (0:ℝ)<3),lt_div_iff₀ ha] at h₄
  exact h₄


end Corner.Centers
