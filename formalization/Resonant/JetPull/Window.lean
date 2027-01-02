module
public import Resonant.JetPull.Angles

@[expose] public noncomputable section
namespace Corner.JetPull
open Set Filter Topology Metric MeasureTheory TopologicalSpace Away Mixed Isolate
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 430000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x y : X} {f : X → Y} {R : Regime ι} {a w : ι → X} {F : ι → X → Y} {G : ι → Y → Z}
  {n k : ℕ} {b : Bool} {M r h : ℝ}
open Physical Folds Crossing Outside
variable {N : ℕ} {d e : Data N} {B : Base N} {v : Normal} {D S T : Set (E N)}
  {U V : Family N} {σ : ι → ℝ} {ξ : ι → E N}
variable {A : Line} {g : ℝ × ℝ → E N}
variable {p : ι → Space} {u : ι → Slot}


structure Window (R : Regime ι) (p : ι → Space) : Prop where
  zero : Tendsto (fun i => (p i).1) R.l (𝓝 0)
  bound : ∀ᶠ i in R.l, |(p i).2.1| ≤ Trial.width (R.h i)

def Tube (R : Regime ι) (u : ι → Slot) := ∀ᶠ i in R.l, |(u i).1| ≤ 2*Rlog (R.h i)

lemma Tube.near (ht : Tube R u) (hp : Near R (fun i => ((0:ℝ),u i)) p) : Window R p := by
  refine ⟨?_,?_⟩
  · simpa only [Prod.fst_sub,sub_zero,Prod.fst_zero] using Tendsto.fst_nhds hp
  have hz : Tendsto (fun i => (p i).2.1 - (u i).1) R.l (𝓝 0) :=
    Tendsto.fst_nhds (Tendsto.snd_nhds hp)
  filter_upwards [ht,hz.abs.eventually (Iic_mem_nhds (by norm_num : |(0:ℝ)| < 1))]
    with i hi hh
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hh)).trans
    (add_le_add le_rfl hi)

def stretch (A : Line) (w : Slot) := A w.2.1 * w.1
def offset (A : Line) (h : ℝ) (w : Slot) := h * stretch A w

lemma amplitude (hs : ContDiff ℝ ∞ A) (hp : Function.Periodic A period) :
    ∃ C > 0, ∀ x, |A x| ≤ C := by
  obtain ⟨C,hC,he⟩ := (repeat_fst hp).bound (hs.continuous.comp continuous_fst)
  exact ⟨C,hC,fun x => he (x,0)⟩

namespace Window
variable (H : Window R p)
include H

lemma down : Tendsto (fun i => timeH (R.h i) (p i).1) R.l (𝓝[>] 0) :=
  time_down H.zero

lemma scale : ∀ᶠ j in R.l, timeH (R.h j) (p j).1 ≤ 2*R.h j := by
  filter_upwards [H.zero.rexp.eventually (Iic_mem_nhds
    (by norm_num : Real.exp 0 < 2)),R.pos] with j hj hp
  exact (mul_le_mul_of_nonneg_left hj hp.le).trans_eq (mul_comm ..)

lemma short (hs : ContDiff ℝ ∞ A) (hp : Function.Periodic A period) :
    ∀ᶠ i in R.l, |offset A (timeH (R.h i) (p i).1) (p i).2| ≤
      Real.sqrt (timeH (R.h i) (p i).1) := by
  obtain ⟨C,hC,he⟩ := amplitude hs hp
  have h0 : Tendsto (fun i => 2*C^2*Trial.rate (R.h i)) R.l (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using (Trial.small.comp R.down).const_mul (2*C^2)
  filter_upwards [H.bound,H.scale,h0.eventually (Iic_mem_nhds one_pos),R.pos,
    H.down.eventually eventually_mem_nhdsWithin] with i hi h₂ h₁ hr hh
  let t := timeH (R.h i) (p i).1
  have ht : 0 < t := hh
  have hb : |stretch A (p i).2| ≤ C * Trial.width (R.h i) := by
    rw [stretch,abs_mul]
    exact mul_le_mul (he _) hi (abs_nonneg _) hC.le
  have hc := mul_le_mul h₂ (pow_le_pow_left₀ (abs_nonneg _) hb 2)
    (sq_nonneg _) (by positivity)
  rw [sq_abs] at hc
  change |t * stretch A (p i).2| ≤ Real.sqrt t
  rw [Real.le_sqrt (abs_nonneg _) ht.le,sq_abs,mul_pow,pow_two t,mul_assoc]
  exact mul_le_of_le_one_right ht.le (hc.trans ((show 2 * R.h i * (C * Trial.width (R.h i))^2 =
    2*C^2*Trial.rate (R.h i) by rw [Trial.rate]; ring).trans_le h₁))

end Window

end Corner.JetPull
