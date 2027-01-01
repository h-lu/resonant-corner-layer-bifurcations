module
public import Resonant.Prescription.Window
public import Resonant.Prescription.Inject

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Turning
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}

variable {γ d₀ J₂ p₀ : ℝ} {A₀ : Past N} {w₀ : Windows}
  {I J : ℕ → ℕ} {Y : Set (Field N)} {X : ℕ → Controls → ScalarChart N}
  {F : ℕ → Controls → ℝ → ℂ → ℂ} {e : ℕ → ℝ} {P₀ : Code → ℕ → Chart N}
  {g₀ : Code → Field N} {u : Code → Controls}

def extend (J : ℕ → ℕ) (q : Code) : Code := q ∘ Function.invFun J

lemma extend_cont (J : ℕ → ℕ) : Continuous (extend J) :=
  continuous_pi fun _ => continuous_apply _

lemma extend_apply (hJ : StrictMono J) (q : Code) (i : ℕ) : extend J q (J i) = q i :=
  congrArg q (Function.leftInverse_invFun hJ.injective i)

lemma small_radius (hw : w₀.valid) (r : ℝ) :
    ∀ᶠ i in atTop, 2*w₀.δ i < (w₀.H i)^r := by
  have hh := hw.1
  filter_upwards [Isolate.small (Locality.flat_centers hh hw.2.2.2.2.2.2.1) r
    (by norm_num : (0:ℝ) < 1/2)] with i hi
  rw [Real.norm_eq_abs,abs_of_pos (hw.2.2.2.2.2.1 i).1] at hi
  change w₀.δ i < 1/2 * (w₀.H i)^r at hi
  linarith only [hi]

def restrictWin (w : Windows) (J : ℕ → ℕ) (r : ℝ) : Windows :=
  ⟨w.H ∘ J,w.δ ∘ J,r,w.M,w.B⟩

lemma valid_restrict (hw : w₀.valid) (hJ : StrictMono J) (hr : 0 < r)
    (hs : ∀ j, 2*w₀.δ (J j) < (w₀.H (J j))^r)
    (hh : ∀ j, (w₀.H (J j))^r < (w₀.H (J j))^w₀.power) :
    (restrictWin w₀ J r).valid := by
  obtain ⟨⟨hp,ha,ht⟩,h₁,_,hM,hB,h₂,hf,hd⟩ := hw
  have hu := hJ.tendsto_atTop
  refine ⟨⟨fun j => hp _,ha.comp_monotone hJ.monotone,ht.comp hu⟩,h₁.comp_strictMono hJ,
    hr,hM,hB,fun j => ⟨(h₂ _).1,hs j⟩,?_,?_⟩
  · intro K hK
    obtain ⟨C,hC,h⟩ := hf K hK
    exact ⟨C,hC,hu.eventually h⟩
  intro i j h
  exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (hd (hJ.injective.ne h))
    ⟨hx.1,hx.2.trans (hh i).le⟩ ⟨hy.1,hy.2.trans (hh j).le⟩


lemma allowance (ha : 0 < a) (hh : Down p.H) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ j, 0 < e j ∧ 3*e j ≤ 1 ∧ 3*e j < a^2 := by
  let e : ℕ → ℝ := fun j => min (min (1/4) (a^2/4)) (p.H j)
  have hp (j) : 0 < e j := lt_min (by positivity) (hh.1 j)
  refine ⟨e,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh.2.2
    (fun j => (hp j).le) (fun j => min_le_right ..),fun j => ⟨hp j,?_,?_⟩⟩
  · have h : e j ≤ 1/4 := (min_le_left ..).trans (min_le_left ..)
    linarith only [h]
  have h : e j ≤ a^2/4 := (min_le_left ..).trans (min_le_right ..)
  linarith only [h,sq_pos_of_pos ha]

lemma raise_power (hh : Down p.H) (r : ℝ) :
    ∀ᶠ i in atTop, (p.H i)^(r+1) < (p.H i)^r := by
  filter_upwards [hh.2.2.eventually (gt_mem_nhds zero_lt_one)] with i hi
  rw [Real.rpow_add_one (hh.1 i).ne']
  exact mul_lt_of_lt_one_right (Real.rpow_pos_of_pos (hh.1 i) r) hi

def pulsed (p : Pulses N) (ε r B : ℝ) (M : ℕ) : Windows :=
  ⟨p.H,fun i => ε*p.nu i,r,M,B⟩

def Ready (p : Pulses N) (d : Data N) (U : Family N) (A₀ : Past N)
    (X : ℕ → Controls → ScalarChart N) (I : ℕ → ℕ) (a r ε b y : ℝ) (i : ℕ) :=
  2*(ε*p.nu i) < (p.H i)^(r+1) ∧ (p.H i)^(r+1) < (p.H i)^r ∧ y ≤ b ∧
  Count d (p.H i) (U (p.H i)) (Iio (-((p.H i)^p.L))) (I i) ∧
  ∀ u, Box u →
    Count (p.dataAt d u) (p.H i) (adjusted p d A₀ i u (p.H i))
      (Iio (-((p.H i)^p.L/2))) (I i) ∧
    |iteratedDeriv 2 (X i u).m 0 + 2*a^2| ≤ b

lemma ready (hw : (pulsed p ε r B M).valid) (hi : AlignedCounts d U p A₀ I)
    (hr : Responses p d a d₀ J₂ r X) (he : Tendsto e atTop (𝓝 0)) (hb : 0 < b) :
    ∀ᶠ i in atTop, Ready p d U A₀ X I a r ε b (e i) i := by
  have hh : Down p.H := hw.1
  filter_upwards [small_radius hw (r+1),raise_power hh r,he.eventually (Iic_mem_nhds hb),
    hi,hr b hb] with i hs hp hy hn h₀
  have hz : |(0:ℝ)| ≤ (p.H i)^r := by rw [abs_zero]; exact Real.rpow_nonneg (hh.1 i).le _
  exact ⟨hs,hp,hy,hn.1,fun u hu => ⟨hn.2 _ hu,(h₀.2.2 0 hz u hu).1⟩⟩

end Corner.Prescription
