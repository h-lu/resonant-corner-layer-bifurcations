module
public import Resonant.StaticRoot.Bounds
public import Resonant.LayerMatch.Interior
public import Resonant.Germ.Powers

@[expose] public noncomputable section
namespace Corner.StaticRoot
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster Away Isolate
open JetEnergy BandTransfer Coverage
variable {N k n m r : ℕ} {B : Base N} {β : Weight B} {U : Family N}
  {v : Normal} {D : Set (E N)} {P : Feet N r} {M : Fin r → Cylinder}
  {a b c h t K L L₀ J T S d ε : ℝ} {I : Set ℝ} {x y : E k}
  {F G : E k → E k} {Φ : E k → ℝ} {e : Fin k → Packet r} {A : ChartData B k}
  {ι : Type} {R : Regime ι} {α θ δ : ι → ℝ} {S₀ : ι → Set ℝ}
  {A₀ : ι → ChartData B k} {e₀ : ι → Fin k → Packet r}

open Corner.Germ (powers powers_iff ordered_snd)
open RankOne (across range_fst over_iff)

variable (H : Chart R β U S₀ A₀ L)
include H

lemma Chart.lift (K : ℝ) : ∀ᶠ T : ℝ in atTop, ∀ᶠ i in R.l,
    ∀ x, ‖x‖ ≤ R.h i ^ T → SupLE B.d ((A₀ i).chart.w 0 x) (R.h i ^ K) := by
  let W (i : ℝ × ι) := {x : E k | ‖x‖ ≤ R.h i.2 ^ i.1}
  let R' := powers R
  have hx : Cost (across R' W) true Prod.snd := by
    intro J
    apply over_iff.mpr
    apply powers_iff.mpr
    filter_upwards [eventually_ge_atTop J] with T hT
    filter_upwards [R.scale] with i hi x hm
    exact le_trans hm (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hT)
  have H' := (H.small.pull (R' := R') (ordered_snd R) (fun _ => rfl)).pull
    (R' := across R' W) (range_fst R' W) (fun _ => rfl)
  exact powers_iff.mp (over_iff.mp (H'.tiny hx K))

lemma Chart.close (hj : BallZero.Jets R (fun i => (A₀ i).chart.G 0) d) (K : ℝ) :
    ∀ᶠ i in R.l, ∃ u, Solves B.d (R.h i) u ∧ SupLE B.d (u - U (R.h i)) (R.h i ^ K) := by
  obtain ⟨L₀,hs⟩ := H.slices
  obtain ⟨T,hT,hr,hl⟩ := ((eventually_ge_atTop L).and
    ((BallZero.roots H.regular hj).and (H.lift (K-1)))).exists
  filter_upwards [hs,hr,hl,R.scale] with i hi hv hh hp
  obtain ⟨x,hx,hg⟩ := hv
  obtain ⟨_,_,he⟩ := hi.2.2.2
  have hx' := hx.trans (Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2 hT)
  refine ⟨_,((he x hx').2 hg).1,?_⟩
  simpa only [show 1+(K-1)=K by ring] using LayerMatch.lift_bound (U := U) hp.1 (hh x hx)

end Corner.StaticRoot
