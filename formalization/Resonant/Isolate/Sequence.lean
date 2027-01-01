module
public import Resonant.Isolate.Band
public import Resonant.Crossing.Windows

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing
variable {B : Base N} {f g φ ψ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
open Away
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {z z' f₀ g₀ : ι → X B} {α β : ι → ℝ}
open Up
variable {O : Opens ℝ} {K : Set ℝ}

lemma shorter (hh : Down H) {p q : ℝ} (hp : p < q) :
    ∀ᶠ i in atTop, H i ^ q < H i ^ p := by
  filter_upwards [hh.2.2.eventually (gt_mem_nhds zero_lt_one)] with i hi
  exact Real.rpow_lt_rpow_of_exponent_gt (hh.1 i) hi hp

lemma shift_at (hh : Down H) {P : ℝ → Prop} (he : ∀ᶠ h in 𝓝[>] (0:ℝ), P h) :
    ∀ᶠ p : ℝ in atTop, ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ H i ^ p → P (timeH (H i) t) :=
  short_iff.mp ((time_down (flat_zero (short_time hh))).eventually he)

lemma rpow_down (hh : Down H) (hL : 0 < L) :
    Tendsto (fun i => H i ^ L) atTop (𝓝 0) := by
  simpa only [Real.zero_rpow hL.ne'] using hh.2.2.rpow_const (Or.inr hL.le)

structure SpectralBand (B : Base N) (U : Family N) (h : ℝ) (i : ℕ)
    (L A₀ p c : ℝ) (ψ : Family N) : Prop where
  band : Band B U h i (h^L) (h^A₀) (h^p) ψ
  speed : ∀ t : ℝ, |t| ≤ h^p → c ≤ deriv (value B U h i) t ∧
    deriv (value B U h i) t = speedForm B.d U (timeH h t) (ψ t)
  start : Count B.d h (U h) (Iio (-(h^L/2))) i ∧ h^A₀ ≤ cube B.d (ψ 0) ∧
    |value B U h i 0| < h^L/2 ∧ ∀ l, Level B.d h (U h) l → l ≠ value B U h i 0 → h^L ≤ |l|

lemma spectral_bands (B : Base N) (hu : SmoothN B.d U) (hw : Weights B.d U)
    (hp : Crossing.Positive B.d U) (hi : Isolated B.d U H L A₀ 1) :
    ∃ c > 0, ∃ I : ℕ → ℕ, SeqFlat H (fun i => value B U (H i) (I i) 0) ∧
      ∀ᶠ p : ℝ in atTop, ∀ᶠ i in atTop, ∃ ψ, SpectralBand B U (H i) (I i) L A₀ p c ψ := by
  obtain ⟨ε,he,hs⟩ := interval B hu
  obtain ⟨I,v,h₀,hc,hf⟩ := frames hs he hw hi
  obtain ⟨c,hc',hb⟩ := hp
  have hε : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 ε := Ioo_mem_nhdsGT he
  have ht := shift_at hi.1 (hε.and hb)
  obtain ⟨q,hq,hq'⟩ := (hf.and ht).exists
  refine ⟨c,hc',I,by simpa only [value_zero] using h₀,?_⟩
  filter_upwards [eventually_gt_atTop q] with p hp
  filter_upwards [hq,hq',hc,shorter hi.1 hp,
    (rpow_down hi.1 hi.2.1).eventually (gt_mem_nhds hc')] with i hg h₁ h₂ hr h₃
  obtain ⟨ψ,hψ⟩ := band (i := I i) (a := H i ^ L) (b := H i ^ A₀) hs (hi.1.1 i) hr
    (fun t ht => ⟨hg t ht,(h₁ t ht).1⟩)
  refine ⟨ψ,hψ,fun t ht => ?_,hψ.initial (Real.rpow_nonneg (hi.1.1 i).le _) h₂⟩
  have hh := h₁ t (ht.trans hr.le)
  have heq := hψ.speed ht hs hh.1
  refine ⟨heq.symm ▸ hh.2 _ ?_ (ψ t) (hψ.mode t ht),heq⟩
  have hm : |value B U (H i) (I i) t| < H i ^ L / 8 := (hψ.frame t ht).margin.center
  change H i ^ L < c at h₃
  linarith only [hm,h₃,hc']

end Corner.Isolate
