module
public import Resonant.LogBounds.Restriction

@[expose] public noncomputable section
namespace Corner.LogBounds
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff RealInnerProductSpace
open RefBuild NormalODE Outside Physical
variable {N : ℕ} {d : Data N} {x y z n : E N} {K O D : Set (E N)}
    {v : Normal} {U : Family N} {Y : E N → Line}
    {χ : Line} {h r s b : ℝ}

open Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {B : Base N} {F : Family N} {u : ℝ → X B} {a t ε : ℝ}
    {ι : Type} {R : Regime ι} {τ : ι → ℝ} {j k : ℕ}

lemma flat_bound (hf : FlatOn d univ F 0) (j : ℕ) (K : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ j (F t) x‖ ≤ t^K := by
  obtain ⟨C,_,hC⟩ := hf.2 j (|K|+1) (by positivity)
  filter_upwards [hC,Zoom.absorb C K] with t ht he x hx
  exact le_trans (by simpa using ht trivial x hx) he

lemma flat_jets {f : ι → X B} (hf : FlatOn B.d univ F 0)
    (he : ∀ᶠ i in R.l, Realizes B (F (R.h i)) (f i)) (n : ℕ) : Jets R true n f := by
  refine Jets.of_spatial ((R.down.eventually hf.1).mono fun _ hi => (hi trivial).1) he ?_ n
  intro j
  let A := fun i => sSup (Set.range fun x : B.d.closed =>
    ‖iteratedFDeriv ℝ j (F (R.h i)) x‖)
  obtain ⟨x,hx⟩ := B.ok.interior_nonempty
  have hs : Nonempty (↥B.d.closed) := ⟨⟨x,subset_closure hx⟩⟩
  refine ⟨A,fun t => ?_,?_⟩
  · filter_upwards [R.down.eventually (flat_bound hf j t)] with i hi
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact hi _ x.2)
  filter_upwards [R.down.eventually (flat_bound hf j 0)] with i hi x hx
  exact le_csSup ⟨_,by rintro _ ⟨y,rfl⟩; exact hi _ y.2⟩ ⟨⟨x,hx⟩,rfl⟩

lemma move_jets {f : ι → X B} {flat : Bool} (ht : Tendsto τ R.l (𝓝 0))
    (hu : Jets (move ht) flat k f) : Jets R flat k f := by
  induction k generalizing f with
  | zero => exact from_move ht hu.value
  | succ k ih =>
    obtain ⟨h,p,hp,hq⟩ := hu
    exact ⟨from_move ht h,p,hp,fun j => ih (hq j)⟩

theorem residual_jets (hs : SmoothN B.d U) (hr : ResidualFlat B.d U)
    (ht : Tendsto τ R.l (𝓝 0)) (j k : ℕ) :
    Jets R true k (fun i =>
      iteratedDeriv j (fun t => err B U (timeH (R.h i) t)) (τ i)) := by
  obtain ⟨ε,he,hg⟩ := interval B hs
  refine move_jets ht (flat_jets (F := logField j (residual B.d U)) (hr j) ?_ k)
  filter_upwards [(time_down ht).eventually (Ioo_mem_nhdsGT he)] with i hi
  exact log_real (h := R.h i) (t := τ i) (err_repr hg hi) j

theorem ref_cost (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (ht : Tendsto τ R.l (𝓝 0)) (j : ℕ) :
    Cost R false (fun i =>
      iteratedDeriv j (fun t => ref B U (timeH (R.h i) t)) (τ i)) := by
  obtain ⟨ε,he,hg⟩ := interval B hu.1
  obtain ⟨A,hA,ha⟩ := reference B.ok hv hl hu j
  refine Cost.of_le (Rate.const R hA.le) ?_
  filter_upwards [(time_down ht).eventually (Ioo_mem_nhdsGT he),(time_down ht).eventually ha]
    with i hi hi'
  rw [ContinuousMap.norm_le _ hA.le]
  intro x
  rw [Real.norm_eq_abs,← log_real (h := R.h i) (t := τ i) (ref_repr hg hi) j x]
  exact hi' _ x.2
end Corner.LogBounds
