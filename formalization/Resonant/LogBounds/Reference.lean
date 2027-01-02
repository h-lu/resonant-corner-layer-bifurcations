module
public import Resonant.LogBounds.Tube
public import Resonant.LogBounds.Wall

@[expose] public noncomputable section
namespace Corner.LogBounds
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff RealInnerProductSpace
open RefBuild NormalODE Outside Physical
variable {N : ℕ} {d : Data N} {x y z n : E N} {K O D : Set (E N)}
    {v : Normal} {U : Family N} {Y : E N → Line}
    {χ : Line} {h r s b : ℝ}


lemma sum_bound {f g : Line} {A B : ℝ} {i : ℕ} (hf : ContDiffAt ℝ ∞ f h)
    (hg : ContDiffAt ℝ ∞ g h)
    (he : |logD i (fun a => f a - g a) h| ≤ A)
    (hb : |logD i g h| ≤ B) : |logD i f h| ≤ A + B := by
  rw [log_sub hf hg] at he
  have ht := abs_add_le (logD i f h - logD i g h) (logD i g h)
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add he hb)

lemma err_bound {C : ℝ} (hC : 0 < C) (hh : h ∈ Ioc (0:ℝ) 1) (q : ℝ) :
    C*h^3/(h+|q|) ≤ C := by
  have hp := hh.1
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left ((pow_le_of_le_one hp.le hh.2 (by decide : (3:ℕ) ≠ 0)).trans
    (le_add_of_nonneg_right (abs_nonneg _))) hC.le

lemma trace_eq (d : Data N) (u : Field N) (hy : y ∈ d.surface) (r : ℝ) :
    traceError d u r y = u (d.atR y r) - d.m (d.atR y r) := by
  by_cases hr : r = 0
  · simp [traceError,Data.m,Data.atR,hr,hy.2]
  simp [traceError,Data.m,hr,sub_add_eq_sub_sub]

lemma displacement (hd : Geometry d) (hv : Calibrated v) (hl : Label d D)
    (hu : Reference v d D U) (i : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ d.closed,
      |logD i (fun a => U a x - d.m x) h| ≤ C := by
  obtain ⟨χ,χb,b,hχ,hb,_,hi,hw,ho⟩ := hu.2.2.2.2
  obtain ⟨A,hA,hI⟩ := hi i 0
  obtain ⟨B,hB,hW⟩ := hw i
  obtain ⟨C,hC,hO⟩ := ho i
  obtain ⟨F,hF,hf⟩ := term_bound hd hv hl hχ i
  obtain ⟨G,hG,hg⟩ := wall_bound hd hb i
  refine ⟨max (A+F) (max (B+G) C),lt_max_of_lt_left (by positivity),?_⟩
  filter_upwards [RefBuild.small,hu.1,hI,hW,hO] with h hh hs he hw ho x hx
  have ht : h ∈ Ioc (0:ℝ) 1 := ⟨hh.1,hh.2.le⟩
  have hr : ContDiffAt ℝ ∞ (fun a => U a x - d.m x) h :=
    ((hs.2 _ hx).comp (f := fun t => (t,x)) h
      (contDiffAt_id.prodMk contDiffAt_const)).sub contDiffAt_const
  by_cases hi : x ∈ d.strip
  · obtain ⟨y,hy,r,hr',rfl⟩ := hi
    obtain ⟨hreg,he'⟩ := hf y hy r (abs_lt.mpr hr') h ht
    refine le_trans (sum_bound hr hreg ?_ he') (le_max_left ..)
    refine le_trans ?_ (err_bound hA ht (d.q (d.atR y r)))
    have ht' := he y hy r (abs_lt.mpr hr')
    simpa only [covNorm,cov,Finset.univ_unique,Finset.sum_singleton,Real.sqrt_sq_eq_abs,
      trace_eq d _ hy] using ht'
  apply le_trans _ (le_max_right ..)
  rcases le_or_gt b (bdryDist d x) with hx'|hx'
  · exact le_trans ((ho x ⟨hx,hi⟩ hx').trans (err_bound hC ht _)) (le_max_right ..)
  obtain ⟨z,hz,n,hn,he⟩ := wall_cover hd hx
  have hmem : bdryDist d x ∈ Ico 0 b := ⟨infDist_nonneg,hx'⟩
  obtain ⟨hreg,he'⟩ := hg z hz n hn _ hmem h ht
  refine le_trans (sum_bound hr hreg ?_ he') (le_max_left ..)
  have hu' := hw z hz n hn _ hmem
  dsimp only at hu'
  rw [← he] at hu'
  exact hu'.trans (err_bound hB ht _)

theorem reference (hd : Geometry d) (hv : Calibrated v) (hl : Label d D)
    (hu : Reference v d D U) (i : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ d.closed,
      |logD i (fun a => U a x) h| ≤ C := by
  obtain ⟨A,hA,hb⟩ := displacement hd hv hl hu i
  have hm : ContinuousOn d.m d.closed := fun _ hx =>
    ((hd.mean_smooth _ hx).continuousAt.add
      (hd.gap_smooth _ hx).continuousAt.abs).continuousWithinAt
  obtain ⟨B,hB⟩ := hd.compact.exists_bound_of_continuousOn hm
  refine ⟨A+|B|,by positivity,?_⟩
  filter_upwards [hu.1,hb] with h hs he x hx
  have hr : ContDiffAt ℝ ∞ (fun t => U t x) h :=
    (hs.2 _ hx).comp (f := fun t => (t,x)) h (contDiffAt_id.prodMk contDiffAt_const)
  exact sum_bound hr (g := fun _ => d.m x) contDiffAt_const (he x hx)
    ((constant i h _).trans ((hB _ hx).trans (le_abs_self _)))
end Corner.LogBounds
