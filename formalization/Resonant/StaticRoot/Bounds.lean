module
public import Resonant.BallZero.Uniform
public import Resonant.LayerMatch.Uniform
public import Resonant.BandTransfer.Fixed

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

structure Chart (R : Regime ι) (β : Weight B) (U : Family N) (S : ι → Set ℝ)
    (A : ι → ChartData B k) (L : ℝ) : Prop where
  jets : FamilyBounds R β U (density N) S A
  slices : ∃ L₀, ∀ᶠ i in R.l, ClusterSlice B.d U β.field (density N)
    (R.h i) (R.h i) 0 L L₀ (S i) (A i).chart
  regular : BallZero.Regular R (fun i => (A i).chart.G 0) L
  small : LayerMatch.Local R (fun _ => 0) A L

variable {T₀ : ι → ℝ → Frame B k} {M₀ : ι → ℝ → MatrixR k}

lemma build (H : Controlled β U (density N) R (fun _ => 0) S₀ false δ T₀ M₀ d L L₀ A₀) :
    Chart R β U S₀ A₀ L := by
  have h := JetEnergy.family H
  have hs : ∀ᶠ i in R.l, ClusterSlice B.d U β.field (density N)
      (R.h i) (R.h i) 0 L L₀ (S₀ i) (A₀ i).chart := H.slices.mono fun _ hh => hh.1
  refine ⟨h,⟨L₀,hs⟩,?_,h.frame,h.inv,h.error,?_⟩
  · obtain ⟨a,ha,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and (H.bounds 4)).exists
    refine ⟨a,ha,?_⟩
    filter_upwards [hs,hb] with i hi hj x hx
    obtain ⟨_,_,hh⟩ := hi.2.2.2
    have hc := (hh _ hx).1.2.2.2.2.2.1
    refine ⟨hc.comp x (contDiffAt_const.prodMk contDiffAt_id), ?_⟩
    rw [SpatialJet.spatial hc]
    refine le_trans ?_ (hj.2 _ hx).1
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ?_)
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (E k))
  · filter_upwards [H.patch.system_near H.setting,H.traced.near,R.pos] with i hs ht hi x hx
    have hv := hs.self_of_nhds
    dsimp only at hv
    have he' := H.traced.sys i
    unfold stream at he'
    rw [← he'] at hv
    have hh := ht.self_of_nhds.chart hv
    have hp : ‖x‖ < 3 * R.h i ^ L := by linarith [Real.rpow_pos_of_pos hi L]
    exact ⟨hh.presented.real _ hp,(hh.wave hp).2⟩
lemma charts (E : Setting β U (density N)) (hS : 0 < S)
    (hs : ∀ᶠ i in R.l, Static β U (density N) (R.h i) (R.h i ^ a) S (S₀ i) k) :
    ∃ L, ∃ A : ι → ChartData B k, Chart R β U S₀ A L := by
  obtain ⟨L,hL⟩ := ((E.fixed_windows hS (R := R) (L := a) hs).constructed E).exists
  obtain ⟨L₀,hL₀⟩ := hL.exists
  obtain ⟨P,δ,T,D,d,A,C⟩ := hL₀.exists
  exact ⟨L,A,build (JetEnergy.pull C (JetEnergy.center R P) (fun _ => rfl))⟩

end Corner.StaticRoot
