module
public import Resonant.Isolate.Realize
public import Resonant.Isolate.Speed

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

lemma near_h {M : ℝ} (hh : 0 < h) (hr : r < M) (ht : |t| ≤ r) :
    ∀ᶠ y in 𝓝 (timeH h t), ∃ u : ℝ, |u| ≤ M ∧ timeH h u = y := by
  have hc : ContinuousAt (fun y => |Real.log (y/h)|) (timeH h t) := by
    have h' : timeH h t / h ≠ 0 := div_ne_zero (mul_pos hh (Real.exp_pos _)).ne' hh.ne'
    exact ((continuousAt_id.div_const _).log h').abs
  have h0 : |Real.log (timeH h t / h)| < M := by
    rw [timeH,mul_div_cancel_left₀ _ hh.ne',Real.log_exp]
    exact ht.trans_lt hr
  filter_upwards [hc.eventually (gt_mem_nhds h0),
    lt_mem_nhds (show 0 < timeH h t from mul_pos hh (Real.exp_pos _))] with y hy hp
  exact ⟨_,le_of_lt (show |Real.log (y/h)| < M from hy),by
    rw [timeH,Real.exp_log (div_pos hp hh),mul_div_cancel₀ _ hh.ne']⟩

def value (B : Base N) (U : Family N) (h : ℝ) (i : ℕ) : Line :=
  level B U i ∘ timeH h

structure Band (B : Base N) (U : Family N) (h : ℝ) (i : ℕ) (a b r : ℝ)
    (ψ : Family N) : Prop where
  pos : 0 < h
  frame : ∀ t : ℝ, |t| ≤ r → Frame B U (timeH h t) i a b
  rep : ∀ t : ℝ, |t| ≤ r → Realizes B (ψ t) (vector B U i (timeH h t))
  joint : ∀ t : ℝ, |t| ≤ r → ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry ψ) (t,x)
  mode : ∀ t : ℝ, |t| ≤ r → Mode B.d (timeH h t) (U (timeH h t)) (value B U h i t) (ψ t)
  smooth : ∀ t : ℝ, |t| ≤ r → ContDiffAt ℝ ∞ (value B U h i) t

lemma band (hs : Interval B U ε) {M : ℝ} (hh : 0 < h) (hr : r < M)
    (hf : ∀ t : ℝ, |t| ≤ M → Frame B U (timeH h t) i a b ∧ timeH h t ∈ Ioo 0 ε) :
    ∃ ψ, Band B U h i a b r ψ := by
  let O : Opens ℝ := ⟨interior {t | Frame B U t i a b ∧ t ∈ Ioo 0 ε},isOpen_interior⟩
  let K := timeH h '' Icc (-r) r
  have hk : IsCompact K := isCompact_Icc.image (time_smooth h).continuous
  have ho : K ⊆ O := by
    rintro _ ⟨t,ht,rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [near_h hh hr (abs_le.mpr ht)] with y hy
    obtain ⟨u,hu,rfl⟩ := hy
    exact hf _ hu
  have hi : (O : Set ℝ) ⊆ Ioo 0 ε := fun _ h => (interior_subset h).2
  have hg (t) (ht : t ∈ O) : Frame B U t i a b := (interior_subset ht).1
  obtain ⟨F,hF⟩ := compact_frame hs hi hg hk ho
  have he (t : ℝ) (ht : |t| ≤ r) := hF (timeH h t) ⟨t,abs_le.mp ht,rfl⟩
  refine ⟨F ∘ timeH h,hh,fun _ ht => (hf _ (ht.trans hr.le)).1,fun _ ht => (he _ ht).1,
    fun t ht x hx => ?_,fun _ ht => (he _ ht).2.2.1,fun t ht =>
      (he _ ht).2.2.2.comp t (time_smooth _).contDiffAt⟩
  exact ((he t ht).2.1 x hx).comp (f := fun z : ℝ × E N => (timeH h z.1,z.2)) (t,x)
    ((((time_smooth h).contDiffAt).comp _ contDiffAt_fst).prodMk contDiffAt_snd)


lemma Band.continue_mode (hb : Band B U h i a b r F) (ht : |t| ≤ r)
    (X₀ : RealChart N) (h₁ : X₀.b = value B U h i) (h₂ : X₀.ψ = F) :
    ContinueMode B.d U h t X₀ ∧ |X₀.b t| < a/8 ∧ b/2 ≤ X₀.M₃ B.d t ∧
      ∀ l, Level B.d (timeH h t) (U (timeH h t)) l → l ≠ X₀.b t → 3*a/4 ≤ |l| := by
  have hf := hb.frame t ht
  unfold ContinueMode RealChart.M₃
  simp only [h₁,h₂,← pair_cube (hb.rep t ht)]
  exact ⟨⟨hb.smooth _ ht,hb.joint _ ht,hb.mode _ ht,hf.margin.count,hf.oriented.2⟩,
    hf.margin.center,hf.lower.le,hf.margin.gap⟩

lemma time_zero (h : ℝ) : timeH h 0 = h := by simp [timeH]

lemma value_zero (B : Base N) (U : Family N) (h : ℝ) (i : ℕ) :
    value B U h i 0 = level B U i h := by rw [value,Function.comp_apply,time_zero]

lemma Band.initial (hb : Band B U h i (h^L) (h^A₀) r F) (hr : 0 ≤ r)
    (hc : Center B U h i L A₀ v) :
    Count B.d h (U h) (Iio (-(h^L/2))) i ∧ h^A₀ ≤ cube B.d (F 0) ∧
    |value B U h i 0| < h^L/2 ∧
    ∀ l, Level B.d h (U h) l → l ≠ value B U h i 0 → h^L ≤ |l| := by
  have ht := abs_zero.le.trans hr
  have hf := hb.frame _ ht
  have hψ := hb.rep _ ht
  rw [time_zero] at hf hψ
  have ho : Oriented B U h i v :=
    ⟨hc.unit,(Real.rpow_pos_of_pos hb.pos A₀).trans_le hc.moment⟩
  rw [value_zero,← pair_cube hψ,vector_eq hf.margin ho]
  exact ⟨hf.margin.below,hc.moment,by linarith [hf.margin.pos,hf.margin.center],hc.gap_level⟩

lemma Band.speed (hb : Band B U h i a b r F) (ht : |t| ≤ r)
    (hs : Interval B U ε) (he : timeH h t ∈ Ioo 0 ε) :
    deriv (value B U h i) t = speedForm B.d U (timeH h t) (F t) := by
  have hl := simple_speed hs he (hb.frame t ht).margin.count (hb.mode t ht)
  have hd := hl.1.differentiableAt (by simp)
  have heq := hl.2.2.2
  rw [RefBuild.log_one hd] at heq
  exact (hd.hasDerivAt.comp t (time_deriv h t)).deriv.trans ((mul_comm ..).trans heq)

end Corner.Isolate
