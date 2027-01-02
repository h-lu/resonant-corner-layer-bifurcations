module
public import Resonant.TubeJets.Calculus
public import Resonant.Shear.Exterior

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


lemma cutoff (hm : Strip.Frame M) (R : Regime ι) :
    Controlled R (fun i p => switch M (R.h i) p.1) := by
  have hc : Cost R false (fun i => (Rlog (R.h i))⁻¹) := by
    apply Cost.of_le (Rate.const R (a := 1) zero_le_one)
    filter_upwards [(Shear.large.comp R.down).eventually (eventually_ge_atTop 1)] with i hi
    have hp : 0 < Rlog (R.h i) := zero_lt_one.trans_le hi
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact inv_le_one_of_one_le₀ hi
  have ht : Controlled R (fun i p => p.1 / Rlog (R.h i)) := by
    simp only [div_eq_mul_inv]
    exact (vertical R).mul (Controlled.fixed hc)
  intro u hu n
  have hk : ∀ᶠ i in R.l, (u i).1 / Rlog (R.h i) ∈ Icc (-2:ℝ) 2 := by
    filter_upwards [hu,R.down.eventually log_pos] with i hi hp
    apply abs_le.mp
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact in_box hi
  exact JetPull.chain (G := fun _ => M.cutoff)
    (JetPull.compact isCompact_Icc (fun _ _ => hm.cut.2.1.contDiffAt) hk n) (ht hu n)

lemma potential (S : Scale) (hu : OnBox R u) (n : ℕ) :
    Path R (fun i => (u i).1) false n (fun _ => S.L.potential) := by
  refine Run.of_iterated (Eventually.of_forall fun _ => S.L.valid.smooth.contDiffAt) ?_
  intro k _
  obtain ⟨C,hC,hb⟩ := (Words.wall S).2 k
  have hc := Cost.const R C
  have he := (Rate.const R (a := (1:ℝ)) zero_le_one).add hu.vertical
  apply Cost.of_le (Rate.prod hc he (Eventually.of_forall fun _ => by positivity))
  filter_upwards with i
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hC,Real.norm_eq_abs]
  exact hb _

lemma linear (S : Scale) (R : Regime ι) :
    Controlled R (fun _ => Strip.linear S) := by
  refine (Controlled.const R 2).mul ?_
  intro u hu n
  exact Run.pre (ContinuousLinearMap.fst ℝ ℝ ℝ) (potential S hu n)


end Corner.TubeJets
