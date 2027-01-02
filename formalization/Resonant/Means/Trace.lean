module
public import Resonant.Means.Jets
public import Resonant.Reference.Result
public import Resonant.Zoom.Converse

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


open Zoom
variable {χ : Line}

def Traced (v : Normal) (d : Data N) (D : Set (E N)) (V : Family N) (χ : Line) :=
  ∃ χb b, Composite v d D V χ χb b

lemma reference (hd : Geometry d) (hv : Calibrated v) (hD : Label d D) (hc : Cut χ d.r₀) :
    ∃ V, Reference v d D V ∧ Traced v d D V χ := by
  obtain ⟨T,W,f,hw,hf⟩ := RefBuild.preliminary_exists hd hv hD
  obtain ⟨χb,b,hb,ht,hA,hB⟩ := hf.boundary
  have he : Traced v d D f χ :=
    ⟨χb,b,hc,hb,ht,hf.inner_trace hd hv hD hw hc,hA,hB⟩
  exact ⟨f,⟨hf.smooth,hf.flat,hf.weights hd hw,⟨RefBuild.central T W,hf.expansion hd hD hw⟩,
    χ,he⟩,he⟩

lemma cov_eq (d : Data N) (p f : Field N) (n : ℕ) :
    cov (d.mean p) f n = cov d f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext y m
    rw [cov,cov,ih]
    rfl

lemma norm_eq (d : Data N) (p f : Field N) (n : ℕ) :
    covNorm (d.mean p) f n = covNorm d f n := by
  funext y
  rw [covNorm,covNorm,Means.cov_eq]

lemma trace_bound (hd : Geometry d) (hv : Calibrated v) (hD : Label d D)
    (hc : Cut χ d.r₀) (j : ℕ) : ∃ K > (0:ℝ), ∀ p, Smooth d.closed p →
      ∀ V, Reference v (d.mean p) D V → Traced v (d.mean p) D V χ →
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ d.surface, ∀ r : ℝ, |r| < d.r₀ →
        covNorm (d.mean p) (traceError (d.mean p) (V h) r) j y ≤ K*h := by
  obtain ⟨K,hK,hk⟩ := core_bound hd hv hD j
  obtain ⟨b,hb⟩ := (isCompact_Icc (a := -d.r₀) (b := d.r₀)).exists_bound_of_continuousOn
    hc.2.1.continuous.continuousOn
  refine ⟨1+|b| * K,by positivity,fun p hp V hV hχ => ?_⟩
  obtain ⟨_,_,hχ⟩ := hχ
  obtain ⟨C,hC,h⟩ := hχ.2.2.2.1 0 j
  have hg := mean_geometry hd hp
  filter_upwards [smoothN hV.1,h,Ioo_mem_nhdsGT (inv_pos.mpr hC)] with t ht he h' z hz r hr
  have hh : 0 < t := h'.1
  have ht' : C*t ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ hC,one_div]
    exact h'.2.le
  let g := fun x => t*χ r * core v d D (r/t) x
  have h₁ : Around z g := (core_reg hd hv hD hz (r/t)).mono fun _ hi => contDiffAt_const.mul hi
  have h₂ := trace_around hg hz hr (f := V t) (fun _ hx => ht.2 _ (subset_closure hx))
  apply (cov_triangle hg hz h₂ h₁ j).trans
  rw [add_mul,one_mul]
  apply add_le_add
  · have hi : covNorm (d.mean p) (traceError (d.mean p) (V t) r - g) j z ≤
        C*t^3/(t+|d.q (d.atR z r)|) := by
      simpa only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one,Pi.sub_def,g,core,innerTerm]
        using! he z hz r hr
    refine hi.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    calc
      _ = C*t*t^2 := by ring
      _ ≤ t^2 := mul_le_of_le_one_left (sq_nonneg _) ht'
      _ ≤ _ := by rw [sq]; gcongr; linarith [abs_nonneg (d.q (d.atR z r))]
  have hχ' : |χ r| ≤ |b| := by
    rw [← Real.norm_eq_abs]
    exact (hb r (abs_le.mp hr.le)).trans (le_abs_self _)
  unfold g
  rw [norm_eq,norm_times,abs_mul,abs_of_pos hh,mul_assoc,mul_comm (|b| * K)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hχ' (hk z hz _)
    (Real.sqrt_nonneg _) (abs_nonneg _)) hh.le

end Corner.Means
