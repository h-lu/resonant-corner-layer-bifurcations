module
public import Resonant.Tail.Targets
public import Resonant.Recurrence.Radii

@[expose] public noncomputable section
namespace Corner.Tail
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N i n k j m : ℕ} {p : Pulses N} {d : Data N} {Ξ : ℕ → Controls → ScalarChart N}
  {v : Normal} {U V : Family N} {D : Set (E N)} {Y : Set (Field N)}
  {a b c x y t ε η ξ δ ν h L q d₀ J₂ pwr γ T ρ p₀ B β : ℝ}
  {H : ℕ → ℝ} {z : Code} {r u : Controls} {A₀ : Past N}
  {F : ℕ → Controls → ℝ → ℂ → ℂ} {hh : Down p.H}

lemma win_subset (hh : Down H) (hq : 1 ≤ q) :
    ∀ᶠ i in atTop, win (H i) q ⊆ Icc (H i/2) (2*H i) := by
  filter_upwards [Recurrence.small_time hh,hh.2.2.eventually (gt_mem_nhds zero_lt_one)]
    with i hi he x hx
  have hp := hh.1 i
  have ht := (Real.rpow_le_rpow_of_exponent_ge hp (le_of_lt he) hq).trans_eq (Real.rpow_one _)
  have hs := hi _ (hx.2.trans ht)
  rwa [timeH,Real.exp_log (div_pos hx.1 hp),mul_div_cancel₀ _ hp.ne'] at hs

lemma separation (hh : Down p.H) (ha : Annuli d D ρ p) :
    ∀ᶠ i in atTop, ∀ j, i < j → 2*p.H j < p.H i / 2 := by
  obtain ⟨a,b,_,_,he⟩ := ha
  filter_upwards [hh.2.2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with i hi j hj
  have hu := (hh.2.1 (show i+1 ≤ j from hj)).trans_lt (he i).1
  nlinarith only [hu,mul_lt_mul_of_pos_right (show p.H i < 1/4 from hi) (hh.1 i)]

lemma flat_nu (hh : Down p.H) (ε : ℝ) :
    SeqFlat p.H (fun i => ε*p.nu i) := by
  intro K _
  obtain ⟨C,hC,h⟩ := ((Minimum.nu_small hh).mul (Control.Rate.fixed p.H ε).poly hh) K
  exact ⟨C,hC,h.mono fun _ hi => (Control.Bound.real.mp hi 0 (by intro i; simp)).1⟩

lemma windows (hh : Down p.H) (ha : Annuli d D ρ p) (hq : 1 ≤ q)
    (he : 0 < ε) (hm : 2 ≤ m) (hb : 0 < B) :
    ∀ᶠ n in atTop, Windows.valid
      ⟨(cut p n).H, fun i => ε*(cut p n).nu i, q, m, B⟩ := by
  filter_upwards [eventually_all (separation hh ha),eventually_all (win_subset hh hq),
    eventually_all (Target.fits hh ε q)] with n hs hw hr
  have h₁ (i j) (hij : i < j) := hs i (index n j) (mono n hij)
  have h₂ (i j) (hij : i < j) :
      Disjoint (win (p.H (index n i)) q) (win (p.H (index n j)) q) := by
    apply disjoint_left.mpr
    exact fun _ hx hy => (h₁ i j hij).not_ge ((hw i hx).1.trans (hw j hy).2)
  refine ⟨down hh n,fun i j hij => ?_,zero_lt_one.trans_le hq,hm,hb,fun i => ?_,?_,?_⟩
  · change p.H (index n j) < p.H (index n i)
    linarith only [h₁ i j hij,hh.1 (index n i)]
  · simp only [nu_eq,H_eq]
    have hp := mul_pos he (Slope.positive hh (index n i))
    exact ⟨hp,by linarith only [hr i,hp]⟩
  · simp only [nu_eq]
    exact flat (flat_nu hh ε) n
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim (h₂ _ _) fun h => (h₂ _ _ h).symm


end Corner.Tail
