module
public import Resonant.Common.Local
public import Resonant.Branches.Rate

@[expose] public noncomputable section
namespace Corner.Common
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Crossing Away Isolate RankOne
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N} {D : Set (E N)} {U V : Family N}
  {v : Normal} {p u w : Field N} {i j k n M : ℕ} {a b c h r s t L A C θ K T β ε : ℝ}
  {ι κ : Type} {R : Regime ι} {H : ℕ → ℝ} {I : ℕ → ℕ} {σ : ι → ℝ} {flat : Bool}


open Mixed Corner.Germ
variable {Z : ι → Stage B}

lemma compare (R : Regime ι) (m : ℝ) :
    ∀ᶠ i in (narrow R).l, R.h i.1 ^ (m+1) ≤ (current R i)^m ∧
      (current R i)^(m+1) ≤ R.h i.1^m := by
  have ht := flat_zero (narrow_var R)
  have hx := ht.rexp.rpow_const (p := m) (Or.inl (Real.exp_pos _).ne')
  have hy := ht.rexp.rpow_const (p := m+1) (Or.inl (Real.exp_pos _).ne')
  have hc := (narrow R).zero.mul hy
  rw [zero_mul] at hc
  have hz := hx.sub (narrow R).zero
  rw [sub_zero] at hz
  filter_upwards [hz.eventually (Ici_mem_nhds (Real.rpow_pos_of_pos (Real.exp_pos _) m)),
    hc.eventually (Iic_mem_nhds zero_lt_one),(narrow R).pos] with i hi hi' hp
  change 0 < R.h i.1 at hp
  simp only [current,timeH,Real.mul_rpow hp.le (Real.exp_pos _).le,Real.rpow_add_one hp.ne']
  exact ⟨mul_le_mul_of_nonneg_left (sub_nonneg.mp hi) (Real.rpow_nonneg hp.le _),
    by rw [mul_assoc]; exact mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) hi'⟩

variable {m : ℝ}

lemma capture (hs : SizeAt R Z K) (hm : 4*K < m) (hT : T < m) :
    ∀ᶠ i in (narrow R).l, Turning.Captures (Z i.1).base (Z i.1).ref (Z i.1).j
      (R.h i.1) K T m i.2 := by
  filter_upwards [RankOne.Size.recovers hs hm,captures (narrow R) B hT,
    (narrow R).pos] with i hr hc hp w hw
  dsimp only
  intro hv he
  refine ⟨hc _ w hv hw,?_⟩
  change 0 < R.h i.1 at hp
  rw [← to_power hp]
  exact hr w hw _ he

lemma small_roots (hc : ControlAt R Z K) (hs : SizeAt R Z K) (m : ℝ) :
    ∀ᶠ i in (narrow R).l, Turning.SmallRoot (Z i.1).base (Z i.1).ref (Z i.1).j
      (R.h i.1) K m i.2 := by
  obtain ⟨q,hq⟩ := (narrow_iff.mp (RankOne.Size.wave_cost hs (m+1))).exists
  filter_upwards [Common.compare R m,Morse.Rates.finite hc q,boxes_iff.mp hq,
    (narrow R).pos] with i he hi hw hp y hy
  have hx := (hi.2 y hy).1
  change 0 < R.h i.1 at hp
  rw [← to_power hp]
  exact (hw _ hx.le).trans he.1

end Corner.Common
