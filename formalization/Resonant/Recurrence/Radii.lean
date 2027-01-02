module
public import Resonant.Recurrence.Screen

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


lemma small_time (hh : Down H) :
    ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ H i →
      H i / 2 ≤ timeH (H i) t ∧ timeH (H i) t ≤ 2*H i := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), Real.exp t ∈ Ioo (1/2:ℝ) 2 :=
    Real.continuous_exp.continuousAt.eventually (isOpen_Ioo.eventually_mem (by norm_num))
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [hh.2.2.eventually (gt_mem_nhds hδ)] with i hi t ht
  have hm : t ∈ ball 0 δ := by rw [mem_ball,Real.dist_eq,sub_zero]; exact ht.trans_lt hi
  obtain ⟨h₁,h₂⟩ := hs hm
  unfold timeH
  constructor
  · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h₁.le (hh.1 i).le
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h₂.le (hh.1 i).le

lemma strip_mono (hle : a ≤ b) : strip d D a ⊆ strip d D b := by
  rintro _ ⟨y,hy,t,ht,rfl⟩
  exact ⟨y,hy,t,abs_le.mp ((abs_le.mpr ht).trans hle),rfl⟩

lemma compare_radii (hh : Down H) (hc : 0 < c) :
    ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ H i →
      c * timeH (H i) t ≤ Real.sqrt (H i)/2 ∧
      Real.sqrt (H i)/2 ≤ Real.sqrt (timeH (H i) t) := by
  have he : Tendsto (fun i => (4*c)*Real.sqrt (H i)) atTop (𝓝 0) := by
    simpa using hh.2.2.sqrt.const_mul (4*c)
  filter_upwards [small_time hh,he.eventually (Iic_mem_nhds zero_lt_one)] with i hi he t ht
  have hp := hh.1 i
  obtain ⟨hl,hu⟩ := hi t ht
  constructor
  · have ha := mul_le_mul_of_nonneg_right (show 4*c*Real.sqrt (H i) ≤ 1 from he)
      (Real.sqrt_nonneg (H i))
    rw [mul_assoc,← sq,Real.sq_sqrt hp.le] at ha
    linarith only [ha,mul_le_mul_of_nonneg_left hu hc.le]
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow,Real.sq_sqrt hp.le]
    linarith

structure Prepared (d : Data N) (D : Set (E N)) (U : Family N) (p : Field N)
    (V : Family N) (M : ℕ) (R h : ℝ) : Prop where
  pos : 0 < h
  inside : ∀ x ∈ d.closed, x ∈ innerSet d D R →
    |(V h x - p x) - (U h x - d.p x)| ≤ h^(M+1)
  outside : ∀ x ∈ d.closed, x ∉ innerSet d D R → h^2 ≤ V h x - p x

lemma prepared (P : Linked v₀ d (d.mean p) D U V) (hv : Calibrated v₀) (hh : Down H) (M : ℕ) :
    ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ H i →
      Prepared d D U p V M (H i) (timeH (H i) t) := by
  obtain ⟨a,ha,c,hc,he⟩ := low_region P.right hv P.label' P.ref'
  filter_upwards [compare_radii hh hc,Common.Series.down_one hh (P.coreTube hv M),
    Common.Series.down_one hh he,Common.Series.down_one hh (Ioo_mem_nhdsGT (half_pos ha))]
    with i hi hj hk hl t ht
  let h := timeH (H i) t
  obtain ⟨h₁,h₂⟩ := hi t ht
  obtain ⟨hp,hs⟩ := hl t ht
  refine ⟨hp,?_,?_⟩
  · intro x hx h'
    have hz := (hj t ht x (strip_mono h₂ h') hx hx).1
    change |2*(U h x-d.p x)/h-2*(V h x-p x)/h| ≤ h^M at hz
    rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,← pow_succ] at hz
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hz).1,(abs_le.mp hz).2])
  · intro x hx h'
    have hz : a < 2*(V h x-p x)/h :=
      lt_of_not_ge (fun h => h' (strip_mono h₁ (hk t ht _ hx h)))
    rw [lt_div_iff₀ hp] at hz
    nlinarith only [hz,mul_lt_mul_of_pos_right hs hp]

end Corner.Recurrence
