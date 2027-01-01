module
public import Resonant.GraphBounds.Functional

@[expose] public noncomputable section
namespace Corner.GraphBounds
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


lemma grow_le (hk : Growth R K) (hb : ∀ᶠ i in R.l, 0 ≤ B i)
    (he : ∀ᶠ i in R.l, B i ≤ K i) : Growth R B :=
  Rate.mono (R := R) (b := false) (A := K) hk hb he

def Estimate (R : Regime ι) (S : Scale) (A : ι → Words.Pairing) :=
  ∃ K, Growth R K ∧ ∀ᶠ i in R.l, ∀ f, rapidWave f →
    size S f ^ 2 ≤ K i * (period * ‖A i f f‖ + period * waveNorm f ^ 2)

lemma Estimate.initial (hc : Estimate R S A) (ha : Equation R S A Y)
    (hy : ∀ᶠ i in R.l, waveNorm (Y i) = 1) : Sized R S Y := by
  obtain ⟨K,hk,he⟩ := hc
  apply grow_le ((hk.mul (Variation.Growth.const Meridian.positive.le) R.scale).add
    (Variation.Growth.const zero_le_one) R.scale) (Eventually.of_forall fun _ => size_nn ..)
  filter_upwards [ha.rapid,ha.solves,he,hy] with i hi hs ht hv
  have hh := ht _ hi
  rw [hs _ hi,hv,norm_zero,mul_zero,zero_add,one_pow,mul_one] at hh
  nlinarith only [hh,sq_nonneg (size S (Y i)-1)]

lemma Estimate.increment (hc : Estimate R S A) (hy : ∀ᶠ i in R.l, rapidWave (Y i))
    (hb : Sized R S Y) (hd : DualBound R S (fun i g => A i g (gen d (Y i)))) :
    Sized R S (fun i => gen d (Y i)) := by
  obtain ⟨K,hk,he⟩ := hc
  obtain ⟨B,hb',hd⟩ := hd
  apply grow_le (hk.mul (hb'.add hb R.scale) R.scale)
    (Eventually.of_forall fun _ => size_nn ..)
  filter_upwards [hy,he,hd,nn hk,nn hb'] with i hi hs ht h0 h1
  have hu := gen_rapid d hi
  have hh := (hs _ hu).trans (mul_le_mul_of_nonneg_left
    (add_le_add (ht _ hu) (mass_step S d hi)) h0)
  rw [mul_comm (size S (gen d (Y i))) (size S (Y i)),← add_mul,← mul_assoc,sq] at hh
  rcases (size_nn S (gen d (Y i))).eq_or_lt with hl|hl
  · rw [← hl]
    exact mul_nonneg h0 (add_nonneg h1 (size_nn ..))
  exact le_of_mul_le_mul_right hh hl

theorem Equation.all (ha : Equation R S A Y) (hc : Estimate R S A)
    (hy : ∀ᶠ i in R.l, waveNorm (Y i) = 1) (s : List Letter) :
    Sized R S (fun i => run s (Y i)) := by
  suffices he : ∀ n, Below R S Y n from he (s.length+1) s (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ h => False.elim ((Nat.not_lt_zero _) h)
  | succ n ih =>
    intro r hr
    cases r with
    | nil => exact hc.initial ha hy
    | cons d r =>
      refine hc.increment (d := d) (ha.rapid.mono fun _ hi => Words.rapid r hi)
        (ih r (by simp only [List.length_cons] at hr; omega)) ?_
      exact ha.defect (r := []) (s := d::r) ih (by simp only [List.length_nil,zero_add]; omega)

lemma Sized.wave (hb : Sized R S Y) (hy : ∀ᶠ i in R.l, rapidWave (Y i)) :
    Growth R (fun i => waveNorm (Y i)) := by
  have ht : Growth R (fun i => size S (Y i)) := hb
  apply grow_le (ht.mul (Variation.Growth.const (inv_nonneg.mpr (Real.sqrt_nonneg period))) R.scale ) (Eventually.of_forall fun _ => Quartic.wave_nonneg _)
  exact hy.mono fun _ hi => (wave_bound S hi).trans_eq (div_eq_mul_inv ..)


end Corner.GraphBounds
