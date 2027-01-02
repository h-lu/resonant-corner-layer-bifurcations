module
public import Resonant.Recurrence.Radii

@[expose] public noncomputable section
namespace Corner.Recurrence
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B : Base N} {x y : E N} {D : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b c k h r s t R C ε L A : ℝ} {u v w z : X B} {H : ℕ → ℝ}
  {v₀ : Normal} {U V : Family N} {σ : Bool}
  {ι : Type} {l : Filter ι}


open Transversality

lemma global_bound (hf : Layer (B.d.mean p) D C M 0 h f)
    (hu : Realizes B f u) (hz : Realizes B p z) (hc : C*h ≤ 1) :
    ‖u-z‖ ≤ 2*‖gap B‖+1 := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  rw [Real.norm_eq_abs,ContinuousMap.sub_apply,← hu,← hz]
  have hq : |B.d.q x| ≤ ‖gap B‖ := (Real.norm_eq_abs _).symm.le.trans
    ((gap B).norm_coe_le_norm x)
  suffices he : abs (f x-p x - |B.d.q x|) ≤ ‖gap B‖ + 1 by
    apply abs_le.mpr
    obtain ⟨hl,hr⟩ := abs_le.mp he
    constructor <;> linarith [abs_nonneg (B.d.q x)]
  by_cases hi : (x:E N) ∈ B.d.strip
  · obtain ⟨y,hy,t,ht,he⟩ := hi
    rw [he]
    exact (Outside.trace_bound hf.2.1 hy (abs_lt.mpr ht)).trans
      (hc.trans (le_add_of_nonneg_left (norm_nonneg _)))
  have h' : |f x - (p x + |B.d.q x|)| ≤ |B.d.q x|/2 := hf.2.1.2.2.2.2 _ ⟨x.2,hi⟩
  rw [← sub_sub] at h'
  linarith [norm_nonneg (gap B)]

lemma screened (hp : Smooth B.d.closed p) (hf : Layer (B.d.mean p) D C M 0 h f)
    (hr : Prepared B.d D U p V M R h) (hc : C*h ≤ 1) (hh : h ≤ 1/2)
    (he : SupLE B.d (f-V h) (h^M/2)) :
    Screen B D U M R h (sample B f) (restricted B hp) := by
  have h₀ := hr.pos
  have hm := hf.2.1.2.2.1.1
  have hu : Realizes B f (sample B f) := read_sample B (classical_cont (d := B.d) hf.2.1.1.2.1)
  refine ⟨global_bound hf hu (fun _ => rfl) hc,?_,?_⟩
  · intro x hx
    rw [ContinuousMap.sub_apply,restricted_apply,← hu]
    have h₁ := hr.inside _ x.2 hx
    have h₂ := he _ x.2
    rw [Pi.sub_apply] at h₂
    rw [pow_succ] at h₁
    have h₃ := mul_le_mul_of_nonneg_left hh (pow_nonneg h₀.le M)
    exact abs_le.mpr (by constructor <;>
      linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2])
  · intro x hx
    rw [ContinuousMap.sub_apply,restricted_apply,← hu]
    have h₁ := hr.outside _ x.2 hx
    have h₂ := (abs_le.mp (he _ x.2)).1
    rw [Pi.sub_apply] at h₂
    linarith [pow_le_pow_of_le_one h₀.le (show h ≤ 1 by linarith) hm,sq_nonneg h]

lemma class_rate (hd : Geometry d) (hv : Calibrated v₀) (hD : Label d D)
    (hu : Reference v₀ d D V) (C : ℝ) (hM : 2 ≤ M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Layer d D C M 0 h f → SupLE d (f-V h) (h^M/2) := by
  obtain ⟨c,hc,he⟩ := Zoom.rate hd hv hD hu C (show Orders M 0 from ⟨hM,le_rfl,one_pos⟩)
  have ht : Tendsto (fun h : ℝ => c*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0:ℝ))).continuousWithinAt (s := Ioi 0)).tendsto.const_mul c
  filter_upwards [he,ht.eventually (Iic_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
    with h he h' f hf x hx
  have hh := hf.2.1.1.1
  refine (he _ hf.2.1 hf.2.2 x hx).trans ?_
  rw [m₀,sub_zero,one_mul,Real.rpow_add hh,Real.rpow_one,Real.rpow_natCast,← mul_assoc]
  simpa only [one_div,inv_mul_eq_div] using mul_le_mul_of_nonneg_right
    (show c*h ≤ 1/2 from h') (pow_nonneg hh.le M)


def admits (B : Base N) (D : Set (E N)) (U : Family N) (C : ℝ) (M : ℕ)
    (R s : ℝ) (p : Field N) (hp : Smooth B.d.closed p) :=
  ∀ t : ℝ, |t| ≤ R^s → ∀ f, Layer (B.d.mean p) D C M 0 (timeH R t) f →
    Screen B D U M R (timeH R t) (sample B f) (restricted B hp)

lemma admits_of_linked (hp : Smooth B.d.closed p) (P : Linked v₀ B.d (B.d.mean p) D U V)
    (hv : Calibrated v₀) (hh : Down H) (C : ℝ) (hM : 2 ≤ M) (hs : 1 < s) :
    ∀ᶠ i in atTop, admits B D U C M (H i) s p hp := by
  have ht : Tendsto (fun h : ℝ => C*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0:ℝ))).continuousWithinAt (s := Ioi 0)).tendsto.const_mul C
  have he := class_rate P.right hv P.label' P.ref' C hM
  have hi := Common.Series.down_one hh (he.and
    ((ht.eventually (Iic_mem_nhds zero_lt_one)).and
      (Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num))))
  filter_upwards [prepared P hv hh M,hi,Isolate.shorter hh hs] with i hr hi hs t ht f hf
  rw [Real.rpow_one] at hs
  have ht' := ht.trans hs.le
  obtain ⟨he,hc,_,hh⟩ := hi _ ht'
  exact screened hp hf (hr _ ht') hc hh.le (he _ hf)

theorem eventual_admits (hv : Calibrated v₀) (hD : Label B.d D) (hu : Reference v₀ B.d D U)
    (hh : Down H) (hr : r < B.d.r₀) (hp : p ∈ CollarMeans B.d D r) (C : ℝ)
    (hM : 2 ≤ M) (hs : 1 < s) :
    ∀ᶠ i in atTop, admits B D U C M (H i) s p hp.1 := by
  obtain ⟨V,hV⟩ := RefBuild.single_reference hv (Means.mean_geometry B.ok hp.1) (D := D) hD
  exact admits_of_linked hp.1 (Means.linked B.ok hD hr hp hu hV) hv hh C hM hs

end Corner.Recurrence
