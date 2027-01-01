module
public import Resonant.Means.Pointwise
public import Resonant.Means.Slices

@[expose] public noncomputable section
namespace Corner.Means
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {p q u w f g φ ψ : Field N} {i j k n M : ℕ} {a b c h r s t L A C θ : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {H : ℕ → ℝ} {I : ℕ → ℕ}


open Isolate RankOne Turning
variable {K T₀ m β δ q₀ : ℝ} {W : ℝ × ℝ → Field N} {χ : Line}

def Admissible (d : Data N) (v : Normal) (D : Set (E N)) (χ : Line) (C : ℝ) (M : ℕ) :=
  ∀ p, Smooth d.closed p → ∀ V, Reference v (d.mean p) D V → Traced v (d.mean p) D V χ →
    ∀ᶠ h in 𝓝[>] (0:ℝ), Within (d.mean p) D V C M h

lemma fixed (hv : Calibrated v) (hD : Label B.d D)
    (hh : Down H) (hM : 2 ≤ M) (hm : m+1 < m₀ M 0) (hs : 1 < s)
    (ha : Admissible B.d v D χ C M) (F : Common.Series B v D H L A)
    (ht : Traced v F.base.d D F.U χ) (ho : Offset B.d F.base.d U F.U H L)
    (hr : ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ H i ^ s →
      Ready (Common.stage (F,i)) (H i) K T₀ m t M)
    (hl : ∀ᶠ i in atTop, ∃ φ W, Turning.Local F.base F.U (F.J i) (H i) L A c K T₀ q₀ β s φ W) :
    Diagrams B.d F.base.d D U H L C M s := by
  have hord : Orders M 0 := ⟨hM,le_rfl,one_pos⟩
  obtain ⟨b,hb,hc⟩ := ((Zoom.converse_single F.base.ok hv hD F.ref hord).and
    (eventually_ge_atTop C)).exists
  have he := Common.Series.down_one hh ((hb.and
    (class_small F.base.ok hv hD F.ref hord b hm)).and (ha _ F.smooth F.U F.ref ht))
  filter_upwards [he,hl,hr,ho,shorter hh hs] with i hi hl hr ho hs
  rw [Real.rpow_one] at hs
  obtain ⟨φ,W,hl⟩ := hl
  refine ⟨_,_,_,ho (F.J i) hl.data.rect.spectrum.start.1,hl.branches ?_⟩
  intro t ht
  obtain ⟨⟨hret,hcap⟩,hw⟩ := hi t (ht.trans hs.le)
  obtain ⟨hg,h₁,h₂,h₃⟩ := hr t ht
  apply exact_slice hl ht (m := m) _ h₂ hc hw
  refine ⟨hg,h₁,fun f hf x hx => (hcap f hf x hx).trans_le ?_,hret⟩
  exact (div_le_self (Real.rpow_nonneg (mul_pos (hh.1 _) (Real.exp_pos _)).le _)
    (by norm_num : (1:ℝ) ≤ 4)).trans h₃

theorem all_series (B : Base N) (hv : Calibrated v) (hD : Label B.d D)
    (hh : Down H) (hL : 0 < L) (A : ℝ) (hχ : Cut χ B.d.r₀) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ C : ℝ in atTop, ∀ᶠ s : ℝ in atTop,
      ∀ F : Common.Series B v D H L A, Traced v F.base.d D F.U χ →
      ∀ U, Offset B.d F.base.d U F.U H L → Diagrams B.d F.base.d D U H L C M s := by
  obtain ⟨K,hc,hs,h⟩ := (Common.windows B hv hD hh hL A).exists
  obtain ⟨T₀,q₀,β,hw⟩ := h.exists
  obtain ⟨m,hm⟩ := exists_gt (max (4*K) T₀)
  obtain ⟨hm,hT⟩ := max_lt_iff.mp hm
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (m+1))] with M hM h'
  have hm' : m+1 < m₀ M 0 := by simpa only [m₀,zero_mul,sub_zero,one_mul] using h'
  have hr := (Common.each_window B v D hh L A).mp (ready hc hs hm hT M)
  filter_upwards [common_class B.ok hv hD hχ hM] with C hC
  filter_upwards [hw,hr,eventually_gt_atTop 1] with s hw hr hs F ht U ho
  obtain ⟨c,hc⟩ := F.fast hv hD
  exact Means.fixed hv hD hh hM hm' hs hC F ht ho (hr F) (hw F c hc)


/-- Common parameters precede the affine space of means. The initial omission remains local
to each mean and all counts use the unperturbed sequence and reference. -/
theorem common_diagrams (hd : Geometry d) (hv : Calibrated v) (hD : Label d D)
    (hu : Reference v d D U) (hi : Isolated d U H L A 2) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ C : ℝ in atTop, ∀ᶠ s : ℝ in atTop,
      ∀ r < d.r₀, ∀ p ∈ CollarMeans d D r, JetEq d.surface p d.p ∧
        Diagrams d (d.mean p) D U H L C M s := by
  obtain ⟨χ,hχ⟩ := RefBuild.cut_exists hd.tube.1
  let B : Base N := ⟨d,hd⟩
  filter_upwards [all_series B hv hD hi.1 hi.2.1 A hχ] with M hM
  filter_upwards [hM] with C hC
  filter_upwards [hC] with s hs r hr p hp
  obtain ⟨V,hV,ht⟩ := reference (mean_geometry hd hp.1) hv (D := D) hD hχ
  obtain ⟨hm,ho⟩ := (linked hd hD hr hp hu hV).isolated hv hi
  obtain ⟨F,hp',hu'⟩ := Common.Series.exists_of_isolated B hp.1 hV hm
  have hbase : F.base.d = d.mean p := congrArg d.mean hp'
  refine ⟨(jets hd hD hr hp).1,?_⟩
  rw [← hbase]
  exact hs F (by rw [hbase,hu']; exact ht) U (by rw [hbase,hu']; exact ho)

end Corner.Means
