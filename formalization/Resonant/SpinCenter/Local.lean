module
public import Resonant.SpinDegree.Ready

@[expose] public noncomputable section
namespace Corner.SpinCenter
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open Away (Regime)
open CubicDecay
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ : ℝ} {n m j : ℕ} {σ : Bool}
  {ι : Type} {R : Regime ι} {N : ι → ℕ}
open BandRank (box)
open BlockDegree (Narrow Ready Enough)
open CenterRank (single)
variable {J : ι → ℕ}
open SpinZero (Hit)
open Centers (energy energy_eq)
open Away (Cost Rate)
variable {s x y r B A : ℝ} {f : Line} {W V : ι → ℝ}

def band (h : ℝ) := Icc (h-h^2) (h+h^2)

lemma inside (h : ℝ) : h ∈ band h :=
  ⟨sub_le_self _ (sq_nonneg _),le_add_of_nonneg_right (sq_nonneg _)⟩

lemma ratio (hh : 0 < h) (ht : t ∈ band h) : |t/h-1| ≤ h := by
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hh,div_le_iff₀ hh]
  constructor <;> linarith [ht.1,ht.2]

lemma small (hh : h ∈ Ioo (0:ℝ) (1/2)) (ht : t ∈ band h) : h/2 < t ∧ t < 2*h := by
  constructor <;> nlinarith [hh.1,hh.2,ht.1,ht.2]

lemma across {P : ℝ → Prop} (he : ∀ᶠ t in 𝓝[>] (0:ℝ), P t) :
    ∀ᶠ i in R.l, ∀ t ∈ band (R.h i), P t := by
  obtain ⟨ε,hε,hh⟩ := (nhdsGT_basis 0).mem_iff.mp he
  filter_upwards [R.down.eventually (Ioo_mem_nhdsGT (half_pos one_pos)),
    R.zero.eventually (gt_mem_nhds (half_pos hε))] with i hi hl t ht
  have hg := small hi ht
  exact hh ⟨(half_pos hi.1).trans hg.1,by linarith [hg.2]⟩

lemma all_high (H : Hit R L N J) :
    ∀ᶠ i in R.l, ∀ t ∈ band (R.h i), High t (N i) := by
  filter_upwards [H.high,R.down.eventually (Ioo_mem_nhdsGT (half_pos one_pos))] with i hi hh t ht
  exact (Real.rpow_le_rpow_of_nonpos (half_pos hh.1) (small hh ht).1.le
    (by norm_num : (-1/3:ℝ) ≤ 0)).trans hi.2

lemma limit (ht : M.toroidal = true) (hw : Waves v M L ψ) (H : Hit R L N J) :
    Tendsto (fun i => energy v M (N i) (J i) (R.h i)) R.l (𝓝 0) := by
  obtain ⟨C,_,he⟩ := Azimuth.band ht hw
  apply squeeze_zero_norm' _ (show Tendsto (fun i => C*R.h i^2) R.l (𝓝 0) by
    simpa using (R.zero.pow 2).const_mul C)
  filter_upwards [H.flat (8:ℕ),R.down.eventually he] with i hi hh
  rw [Real.norm_eq_abs]
  exact hh _ _ false (by simpa only [Azimuth.Hit,Real.rpow_natCast] using hi false)

lemma reach (ht : M.toroidal = true) (hw : Waves v M L ψ) (H : Hit R L N J) (hc : 0 < c) :
    ∀ᶠ i in R.l, ∀ t ∈ band (R.h i), |energy v M (N i) (J i) t| < c := by
  let F (z : ℝ × ℝ) := z.1^2*(z.2+v.a)-v.a
  have he : ∀ᶠ z in 𝓝 ((1:ℝ),(0:ℝ)), |F z| < c :=
    (show Continuous F by unfold F; fun_prop).abs.continuousAt
      (gt_mem_nhds (by simpa [F] using hc))
  obtain ⟨D,hD,W,hW,hall⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨δ,hδ,h'⟩ := Metric.mem_nhds_iff.mp hD
  filter_upwards [R.pos,R.zero.eventually (gt_mem_nhds hδ),(limit ht hw H).eventually hW]
    with i hp hl hi t hm
  have ht' : t / R.h i ∈ D := h' (by
    rw [Metric.mem_ball,Real.dist_eq]; exact (ratio hp hm).trans_lt hl)
  have hh := hall (show (t/R.h i, energy v M (N i) (J i) (R.h i)) ∈ D ×ˢ W from ⟨ht',hi⟩)
  change |F _| < c at hh
  convert hh using 2
  unfold F energy
  field_simp
  ring

lemma near (ht : M.toroidal = true) (hw : Waves v M L ψ) (H : Hit R L N J) (hc : 0 < c) :
    ∀ᶠ i in R.l, ∀ t ∈ band (R.h i), NearEnergy v M L c t (N i) (J i) := by
  filter_upwards [reach ht hw H hc] with i hi t ht'
  exact ⟨.inl ht,.inl (by simpa [Centers.comparison,hw.2.1 ht,avg] using (hi t ht').le)⟩

lemma fast (hv : Calibrated v) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) (H : Hit R L N J) :
    ∀ᶠ i in R.l, ∀ σ, LocallyLipschitzOn (band (R.h i))
      (fun t => L t (N i) (J i) σ) ∧
      ∀ᵐ t ∂volume.restrict (band (R.h i)), 1 ≤ deriv (fun a => L a (N i) (J i) σ) t := by
  obtain ⟨c,hc,C,hC,ε,hε,_,hl,_,hd,_⟩ := hw.2.2
  have h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 ε ∧ t < v.a/2 ∧ C*t^2 < v.a/2 := by
    have he : Tendsto (fun t => C*t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (Azimuth.small.pow 2).const_mul C
    filter_upwards [Ioo_mem_nhdsGT hε,Azimuth.small.eventually (gt_mem_nhds (half_pos hv.a_pos)),
      he.eventually (gt_mem_nhds (half_pos hv.a_pos))] with t hh ht' hm
    exact ⟨hh,ht',hm⟩
  filter_upwards [across (R := R) h₀,near ht hw H hc,reach ht hw H (half_pos hv.a_pos)]
    with i he hn hg σ
  have hi : band (R.h i) ⊆ Ioo 0 ε := fun t ht' => (he t ht').1
  refine ⟨(hl (N i) (J i) σ).mono hi,?_⟩
  filter_upwards [ae_restrict_mem (show MeasurableSet (band (R.h i)) from measurableSet_Icc),
    ae_restrict_of_ae_restrict_of_subset hi hd] with t ht' hh
  obtain ⟨hf,hs⟩ := hh _ _ (hn t ht') σ
  rw [RefBuild.log_one hf,ht,ite_eq_left rfl] at hs
  have hm := (abs_lt.mp (hg t ht')).1
  rw [energy_eq] at hm
  apply le_of_mul_le_mul_left _ (hi ht').1
  linarith [(abs_le.mp hs).1,(he _ ht').2.1,(he _ ht').2.2]

end Corner.SpinCenter
