module
public import Resonant.ModelTail.Range

@[expose] public noncomputable section
namespace Corner.ModelTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}
variable {δ : ℝ}
open GraphBounds


structure Jets (R : Regime ι) (Y : ι → Wave) : Prop where
  rapid : ∀ᶠ i in R.l, rapidWave (Y i)
  growth : ∀ s, Growth R (fun i => waveNorm (run s (Y i)))

lemma Jets.step (hy : Jets R Y) (d : Letter) : Jets R (fun i => gen d (Y i)) := by
  refine ⟨hy.rapid.mono (fun _ h => gen_rapid d h),fun s => ?_⟩
  simpa only [Words.append,run] using hy.growth (s++[d])

lemma Jets.rhs (hy : Jets R Y) (r : List Letter) (S : Scale) :
    DualBound R S (fun i g => bracket (run r g) (Y i)) := by
  induction r generalizing Y with
  | nil =>
    have hp := Meridian.positive
    refine ⟨_,(Variation.Growth.const (a := period / Real.sqrt period)
      (by positivity)).mul (hy.growth []) R.scale,?_⟩
    filter_upwards [hy.rapid] with i hi g hg
    simp only [run]
    refine (mul_le_mul_of_nonneg_left ((Quartic.norm_bound hg hi).trans
      (mul_le_mul_of_nonneg_right (wave_bound S hg) (Quartic.wave_nonneg _))) hp.le).trans_eq ?_
    ring
  | cons d r ih =>
    obtain ⟨K,hk,he⟩ := ih (hy.step d)
    refine ⟨K,hk,?_⟩
    filter_upwards [hy.rapid,he] with i hi ht g hg
    rw [run,eq_neg_of_add_eq_zero_left (skew d (Words.rapid r hg) hi),norm_neg]
    exact ht _ hg

structure Forced (R : Regime ι) (S : Scale) (A : ι → Words.Pairing) (Y W : ι → Wave) :
    Prop where
  rapid : ∀ᶠ i in R.l, rapidWave (Y i)
  solves : ∀ᶠ i in R.l, ∀ g, rapidWave g → A i g (Y i) = bracket g (W i)
  rhs : Jets R W
  regular : ∀ d, GraphBounds.Regular R S (fun i => Words.comm d (A i))

lemma Forced.defect (ha : Forced R S A Y W) (hb : Below R S Y n)
    (he : r.length + s.length ≤ n) :
    DualBound R S (fun i g => A i (run r g) (run s (Y i))) := by
  induction s generalizing r with
  | nil =>
    exact (ha.rhs.rhs r S).congr (ha.solves.mono fun i hi g hg => hi _ (Words.rapid r hg))
  | cons d s ih =>
    simp only [List.length_cons] at he
    refine (((ha.regular d).transfer (r := r) (s := s) ha.rapid hb (by omega)).sub
      (ih (r := d::r) (by simp only [List.length_cons]; omega))).congr ?_
    exact Eventually.of_forall fun i g _ => by simp [Words.comm,run]

lemma Forced.initial (ha : Forced R S A Y W) (hc : Estimate R S A)
    (hy : Growth R (fun i => waveNorm (Y i))) : Sized R S Y := by
  obtain ⟨K,hk,he⟩ := hc
  have hp := Variation.Growth.const (L := R.l) (δ := R.h) Meridian.positive.le
  have hh := (hp.mul (hy.mul (ha.rhs.growth []) R.scale) R.scale).add
    (hp.mul (hy.mul hy R.scale) R.scale) R.scale
  apply grow_le ((hk.mul hh R.scale).add (Variation.Growth.const zero_le_one) R.scale)
    (Eventually.of_forall fun _ => size_nn ..)
  filter_upwards [ha.rapid,ha.rhs.rapid,ha.solves,he,nn hk] with i hi hw hs ht hv
  have hr := ht _ hi
  rw [hs _ hi,sq (waveNorm _)] at hr
  have hj := hr.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (Quartic.norm_bound hi hw) Meridian.positive.le) _) hv)
  simp only [run]
  nlinarith only [hj,sq_nonneg (size S (Y i)-1)]

theorem Forced.jets (ha : Forced R S A Y W) (hc : Estimate R S A)
    (hy : Growth R (fun i => waveNorm (Y i))) : Jets R Y := by
  suffices he : ∀ n, Below R S Y n from ⟨ha.rapid,fun s =>
    (he (s.length+1) s (Nat.lt_succ_self _)).wave (ha.rapid.mono fun _ hi => Words.rapid s hi)⟩
  intro n
  induction n with
  | zero => exact fun _ h => False.elim ((Nat.not_lt_zero _) h)
  | succ n ih =>
    intro r hr
    cases r with
    | nil => exact ha.initial hc hy
    | cons d r =>
      refine hc.increment (d := d) (ha.rapid.mono fun _ hi => Words.rapid r hi)
        (ih r (by simp only [List.length_cons] at hr; omega)) ?_
      exact ha.defect (r := []) (s := d::r) ih (by simp only [List.length_nil,zero_add]; omega)

end Corner.ModelTail
