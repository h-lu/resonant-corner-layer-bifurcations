module
public import Resonant.TubeJets.Supremum

@[expose] public noncomputable section
namespace Corner.TubeJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {P Q : Strip.Field} {p q : Plane}
  {ι : Type} {R : Regime ι} {u : ι → Plane} {F G : ι → Strip.Field} {I J : Axis}
  {h z x a b : ℝ} {n k : ℕ} {d₁ : Data 2} {D₁ : Set (Corner.E 2)} {U : Family 2}


lemma Controlled.fixed {a : ι → ℝ} (ha : Cost R false a) :
    Controlled R (fun i _ => a i) := fun _ _ _ => Run.fixed ha

lemma Controlled.const (R : Regime ι) (a : ℝ) :
    Controlled R (fun _ _ => a) := Controlled.fixed (Cost.const R a)

lemma Controlled.time (R : Regime ι) :
    Controlled R (fun i _ => R.h i) := Controlled.fixed (Cost.h R)

lemma Controlled.mul (hf : Controlled R F) (hg : Controlled R G) :
    Controlled R (fun i p => F i p * G i p) := fun _ hu n => (hf hu n).mul (hg hu n)

lemma Controlled.pow (hf : Controlled R F) (k : ℕ) :
    Controlled R (fun i p => F i p ^ k) := fun _ hu n => (hf hu n).pow k

lemma Controlled.add (hf : Controlled R F) (hg : Controlled R G) :
    Controlled R (fun i p => F i p + G i p) := fun _ hu n => (hf hu n).add (hg hu n)

lemma Controlled.sub (hf : Controlled R F) (hg : Controlled R G) :
    Controlled R (fun i p => F i p - G i p) := fun _ hu n => (hf hu n).sub (hg hu n)

lemma Controlled.neg (hf : Controlled R F) :
    Controlled R (fun i p => - F i p) := fun _ hu n => (hf hu n).neg

lemma Controlled.partial (hf : Controlled R F) (q : Plane) :
    Controlled R (fun i p => fderiv ℝ (F i) p q) := fun _ hu n =>
  (hf hu (n+1)).next (Cost.const R q)

lemma OnBox.vertical (hu : OnBox R u) : Cost R false (fun i => (u i).1) := by
  apply Cost.of_le (Rate.power R (-1))
  filter_upwards [hu,R.pos,(Strip.shrink.comp R.down).eventually (Iic_mem_nhds zero_lt_one)]
    with i hi hp hw
  rw [Real.norm_eq_abs,Real.rpow_neg hp.le,Real.rpow_one,← one_div,le_div_iff₀ hp,mul_comm]
  exact (mul_le_mul_of_nonneg_left (in_box hi) hp.le).trans hw

lemma OnBox.angular (hu : OnBox R u) : Cost R false (fun i => (u i).2) := by
  apply Cost.of_le (Rate.const R Meridian.positive.le)
  filter_upwards [hu] with i hi
  rw [Real.norm_eq_abs,abs_of_nonneg hi.2.1]
  exact hi.2.2

lemma OnBox.cost (hu : OnBox R u) : Cost R false u := hu.vertical.prod hu.angular

lemma vertical (R : Regime ι) : Controlled R (fun _ p => p.1) :=
  fun _ hu _ => Run.linear (ContinuousLinearMap.fst ℝ ℝ ℝ) hu.cost

lemma angular (R : Regime ι) : Controlled R (fun _ p => p.2) :=
  fun _ hu _ => Run.linear (ContinuousLinearMap.snd ℝ ℝ ℝ) hu.cost

lemma OnBox.shrink (hu : OnBox R u) : Tendsto (fun i => R.h i*(u i).1) R.l (𝓝 0) := by
  apply squeeze_zero_norm' _ (Strip.shrink.comp R.down)
  filter_upwards [hu,R.pos] with i hi hp
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (in_box hi) hp.le

lemma smooth (hP : Band.Smooth P) (R : Regime ι) :
    Controlled R (fun i p => P (Band.rescale (R.h i) p)) := by
  intro u hu n
  obtain ⟨a,b,_,hb,ha⟩ := exists_Icc_mem_subset_of_mem_nhds hP.reg
  let K := Icc a b ×ˢ Icc 0 period
  have hk : ∀ᶠ i in R.l, Band.rescale (R.h i) (u i) ∈ K :=
    ((hu.shrink.eventually hb).and hu).mono fun i hi => ⟨hi.1,hi.2.2⟩
  exact JetPull.chain (F := fun i => Band.rescale (R.h i)) (G := fun _ => P)
    (JetPull.compact (S := K) (isCompact_Icc.prod isCompact_Icc) (fun p hp => ha hp.1 p.2) hk n)
    ((((Controlled.time R).mul (vertical R)) hu n).prod (angular R hu n))


end Corner.TubeJets
