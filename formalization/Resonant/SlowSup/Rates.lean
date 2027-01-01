module
public import Resonant.SlowSup.Value

@[expose] public noncomputable section
namespace Corner.SlowSup
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}
open Strip
open Rungs (Ground weight_nn)
open Words (cell comm slope)
variable {I J : Axis} {F G : Strip.Field} {q s D : ℝ} {p : Plane}
open SlowEnergy (angle size speed root_pos size_nn wave_le vertical)
open SlowEnergy renaming root → tenth
open Orbit
variable {φ : Orbit.Plane → ℂ}
open Away (Regime)
variable {ι : Type} {R : Regime ι} {X Y Z : ι → ℝ} {d e₁ e₂ : ℤ} {U V W : ι → Wave} {N : ι → ℕ}

def Bound (R : Regime ι) (d : ℤ) (X : ι → ℝ) :=
  ∃ C > 0, ∀ᶠ i in R.l, 0 ≤ X i ∧ X i ≤ C*tenth (R.h i)^d

namespace Bound

lemma nn (hx : Bound R d X) : ∀ᶠ i in R.l, 0 ≤ X i := by
  obtain ⟨_,_,he⟩ := hx
  exact he.mono fun _ hi => hi.1

lemma mono (hx : Bound R d X) (hn : ∀ i, 0 ≤ Y i) (he : ∀ᶠ i in R.l, Y i ≤ X i) :
    Bound R d Y := by
  obtain ⟨C,hC,h⟩ := hx
  exact ⟨C,hC,(he.and h).mono fun i hi => ⟨hn i,hi.1.trans hi.2.2⟩⟩

lemma congr (hx : Bound R d X) (he : ∀ᶠ i in R.l, Y i = X i) : Bound R d Y := by
  obtain ⟨C,hC,h⟩ := hx
  exact ⟨C,hC,(he.and h).mono fun i hi => hi.1.symm ▸ hi.2⟩

lemma lower (hx : Bound R d X) (he : e₁ ≤ d) : Bound R e₁ X := by
  obtain ⟨C,hC,h⟩ := hx
  refine ⟨C,hC,?_⟩
  filter_upwards [h,R.down.eventually SlowEnergy.small] with i hi hs
  exact ⟨hi.1,hi.2.trans (mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right_of_le_one₀ hs.1 hs.2.1 he) hC.le)⟩

lemma add (hx : Bound R d X) (hy : Bound R d Y) : Bound R d (fun i => X i + Y i) := by
  obtain ⟨A,hA,h⟩ := hx
  obtain ⟨B,hB,g⟩ := hy
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [h,g] with i hi hj
  rw [add_mul]
  exact ⟨add_nonneg hi.1 hj.1,add_le_add hi.2 hj.2⟩

lemma mul (hx : Bound R e₁ X) (hy : Bound R e₂ Y) :
    Bound R (e₁+e₂) (fun i => X i * Y i) := by
  obtain ⟨A,hA,h⟩ := hx
  obtain ⟨B,hB,g⟩ := hy
  refine ⟨A*B,by positivity,?_⟩
  filter_upwards [h,g,R.pos] with i hi hj hp
  rw [zpow_add₀ (root_pos hp).ne',mul_mul_mul_comm]
  exact ⟨mul_nonneg hi.1 hj.1,mul_le_mul hi.2 hj.2 hj.1 (hi.1.trans hi.2)⟩

lemma mul' (hx : Bound R e₁ X) (hy : Bound R e₂ Y) (he : d ≤ e₁+e₂ := by omega) :
    Bound R d (fun i => X i * Y i) := (hx.mul hy).lower he

lemma const (R : Regime ι) (hc : 0 ≤ c) : Bound R 0 (fun _ => c) :=
  ⟨c+1,by positivity,Eventually.of_forall fun _ => ⟨hc,by simp⟩⟩

lemma scale (hx : Bound R d X) (hc : 0 ≤ c) : Bound R d (fun i => c*X i) :=
  (const R hc).mul' hx

lemma power (R : Regime ι) (d : ℤ) :
    Bound R d (fun i => tenth (R.h i)^d) := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [R.pos] with i hi
  rw [one_mul]
  exact ⟨zpow_nonneg (root_pos hi).le _,le_rfl⟩

lemma pow (R : Regime ι) (n : ℕ) :
    Bound R (n:ℤ) (fun i => tenth (R.h i)^n) := by
  simpa only [zpow_natCast] using power R n

lemma height (R : Regime ι) : Bound R 10 R.h :=
  (pow R 10).congr (R.pos.mono fun _ hi => (SlowEnergy.root_power hi.le).symm)

lemma speed_pow (R : Regime ι) (n : ℕ) :
    Bound R (-6*n) (fun i => speed (R.h i)^n) := by
  apply (power R _).congr
  filter_upwards with i
  rw [neg_mul,zpow_neg,← show ((6*n:ℕ):ℤ) = 6*n by push_cast; rfl,zpow_natCast,pow_mul,
    SlowEnergy.speed,inv_pow]

lemma sqrt (hx : Bound R (d+d) X) : Bound R d (fun i => Real.sqrt (X i)) := by
  obtain ⟨C,hC,h⟩ := hx
  refine ⟨Real.sqrt C,by positivity,?_⟩
  filter_upwards [h,R.pos] with i hi hp
  have ht := root_pos hp
  refine ⟨Real.sqrt_nonneg _,(Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)⟩
  rw [mul_pow,Real.sq_sqrt hC.le,sq,← zpow_add₀ ht.ne']
  exact hi.2

lemma tends (hx : Bound R d X) (hd : 0 < d := by norm_num) : Tendsto X R.l (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := hx.lower (show 1 ≤ d by omega)
  have he := (SlowEnergy.root_zero.comp R.down).const_mul C
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (h.mono fun _ hi => hi.1) ?_
  simpa only [zpow_one,Function.comp_def] using h.mono fun _ hi => hi.2

end Bound

end Corner.SlowSup
