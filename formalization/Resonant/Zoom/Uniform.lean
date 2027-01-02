module
public import Resonant.Zoom.Norm

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped Classical ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



lemma ref_trace_bound (hd : Geometry d) (hv : Calibrated v) (hD : Label d D')
    (hR : Reference v d D' R) (j : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ d.surface, ∀ r : ℝ, |r| < d.r₀ →
      covNorm d (traceError d (R h) r) j y ≤ C*h := by
  obtain ⟨χ,χb,b,hc⟩ := hR.2.2.2.2
  obtain ⟨K,hK,hk⟩ := core_bound hd hv hD j
  obtain ⟨C,hC,hb⟩ := hc.2.2.2.1 0 j
  obtain ⟨D,hB⟩ := (isCompact_Icc (a := -d.r₀) (b := d.r₀)).exists_bound_of_continuousOn
    hc.1.2.1.continuous.continuousOn
  refine ⟨C+|D| * K,by positivity,?_⟩
  filter_upwards [smoothN hR.1,hb,eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one : Iio (1:ℝ) ∈ 𝓝 0)]
    with t ht he hp ht' z hz r hr
  have hh : 0 < t := hp
  have h1 : t < 1 := ht'
  let g := fun x => t*χ r * core v d D' (r/t) x
  have hg : Around z g := (core_reg hd hv hD hz (r/t)).mono fun _ hi => contDiffAt_const.mul hi
  have hf := trace_around hd hz hr (f := R t) (fun _ hx => ht.2 _ (subset_closure hx))
  apply (cov_triangle hd hz hf hg j).trans
  rw [add_mul]
  apply add_le_add
  · have hi : covNorm d (traceError d (R t) r - g) j z ≤ C*t^3/(t+|d.q (d.atR z r)|) := by
      simpa only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one,Pi.sub_def,g,core,innerTerm]
        using he z hz r hr
    refine hi.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    have h2 := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ C*t^2 by positivity)
    nlinarith [show 0 ≤ C*t*|d.q (d.atR z r)| by positivity]
  · have hχ : |χ r| ≤ |D| := by
      rw [← Real.norm_eq_abs]
      exact (hB r (abs_le.mp hr.le)).trans (le_abs_self _)
    unfold g
    rw [norm_times,abs_mul,abs_of_pos hh,mul_assoc,mul_comm (|D| * K)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hχ (hk z hz _)
      (Real.sqrt_nonneg _) (abs_nonneg _)) hh.le

lemma restrict_sub (d : Data N) (f g : Field N) (s : ℝ) :
    restrict d (f-g) s = traceError d f s - traceError d g s := by
  funext y
  simp only [restrict,Pi.sub_apply,traceError]
  ring

lemma restrict_bound (hd : Geometry d) (hs : Smooth d.Ω g) (hm : Member d B M θ ρ f)
    (hy : y ∈ d.surface) (hr : |s| < d.r₀) (hρ : ρ ≤ 1)
    (hc : covNorm d (traceError d g s) M y ≤ C*ρ) (hC : 0 < C) :
    covNorm d (restrict d (f-g) s) M y ≤ (B+C) * ρ^(1-θ*M) := by
  rw [restrict_sub,add_mul]
  refine (norm_minus hd hy (trace_around hd hy hr (interior_smooth hd hm.1))
    (trace_around hd hy hr hs) M).trans
      (add_le_add (hm.2.2.2.1 y hy s hr M le_rfl) (hc.trans ?_))
  have hθ := hm.2.2.1.2.1
  apply mul_le_mul_of_nonneg_left _ hC.le
  simpa using Real.rpow_le_rpow_of_exponent_ge hm.1.1 hρ
    (show 1-θ*M ≤ (1:ℝ) from sub_le_self _ (by positivity))


end Corner.Zoom

