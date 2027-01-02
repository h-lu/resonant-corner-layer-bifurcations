module
public import Resonant.Locality.Peak

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Zoom
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y z : E N} {D Ω : Set (E N)} {U V : Family N}
  {v : Normal} {u w f g : Field N} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι}


variable {T : Collar d}

lemma strip_coord (T : Collar d) (hD : Label d D) (hb : b < d.r₀) (hx : x ∈ strip d D b) :
    x = d.atR (T.π x) (T.ρ x) ∧ T.π x ∈ D ∧ |T.ρ x| ≤ b := by
  obtain ⟨y,hy,t,ht,rfl⟩ := hx
  have he := T.inverse y (hD.1 hy) t ((abs_le.mpr ht).trans_lt (hb.trans T.radius))
  rw [he.1,he.2]
  exact ⟨rfl,hy,abs_le.mpr ht⟩

lemma Neutral.of_const (hd : Geometry d) (hD : Label d D) (hb : b < d.r₀)
    (hg : ContDiff ℝ 2 g) (he : ∀ x ∉ strip d D b, g =ᶠ[𝓝 x] fun _ => c) : Neutral d g := by
  refine ⟨hg,fun x hx => ?_⟩
  rw [hd.isOpen.frontier_eq] at hx
  rw [(he x (fun h => hx.2 (strip_domain hd hD hb h))).fderiv_eq,fderiv_fun_const]
  rfl

lemma SliceCut.weights (hf : SliceCut d D a b f) (hd : Geometry d) (hD : Label d D)
    (T : Collar d) : Neutral d (f*T.ρ) ∧ Neutral d (1-f) := by
  constructor
  · have he : ∀ x ∉ strip d D b, f*T.ρ =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      intro x hx
      filter_upwards [hf.off hx] with y hy
      simp [hy]
    refine Neutral.of_const hd hD hf.stop (contDiff_iff_contDiffAt.mpr fun x => ?_) he
    by_cases hx : x ∈ strip d D b
    · have hr : x ∈ RefBuild.region T := by
        obtain ⟨y,hy,t,ht,rfl⟩ := hx
        exact RefBuild.atR_mem hd (hD.1 hy) ((abs_le.mpr ht).trans_lt (hf.stop.trans T.radius))
      exact (hf.reg.contDiffAt.mul (RefBuild.coord_smooth T _ hr)).of_le (by simp)
    exact contDiffAt_const.congr_of_eventuallyEq (he _ hx)
  refine Neutral.of_const hd hD hf.stop ((contDiff_const.sub hf.reg).of_le (by simp))
    (c := 1) ?_
  intro x hx
  filter_upwards [hf.off hx] with y hy
  simp [hy]

lemma SliceCut.small (hf : SliceCut d D a b f) (hD : Label d D) (T : Collar d)
    (hr : r ≤ a) (hx : x ∈ strip d D r) :
    |(f*T.ρ) x| ≤ r ∧ |(1-f) x| ≤ r := by
  have hc := (strip_coord T hD (hr.trans_lt (hf.lt.trans hf.stop)) hx).2.2
  have he := hf.on _ (show x ∈ strip d D a by
    obtain ⟨y,hy,t,ht,rfl⟩ := hx
    exact ⟨y,hy,t,abs_le.mp ((abs_le.mpr ht).trans hr),rfl⟩)
  simpa [he] using And.intro hc ((abs_nonneg _).trans hc)

lemma SliceCut.large (hf : SliceCut d D a b f) (hD : Label d D) (T : Collar d)
    (hr : r ≤ 1) (hx : x ∉ strip d D r) :
    r/2 ≤ |(f*T.ρ) x| ∨ r/2 ≤ |(1-f) x| := by
  by_cases he : f x ≤ 1/2
  · right
    rw [Pi.sub_apply,Pi.one_apply]
    exact (show r/2 ≤ 1 - f x by linarith).trans (le_abs_self _)
  have hx' := hf.supp (subset_tsupport f (show x ∈ Function.support f from
    (show 0 < f x by linarith).ne'))
  have ht := strip_coord T hD hf.stop hx'
  have hr' : r ≤ |T.ρ x| := le_of_not_ge fun h => hx ⟨_,ht.2.1,_,abs_le.mp h,ht.1⟩
  left
  rw [Pi.mul_apply,abs_mul,div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_left hr' (by norm_num : 0 ≤ (2:ℝ)⁻¹)).trans
    (mul_le_mul_of_nonneg_right ((show 2⁻¹ ≤ f x by linarith).trans (le_abs_self _)) (abs_nonneg _))

end Corner.Locality
