module
public import Resonant.FlatChoice.Diagonal

@[expose] public noncomputable section
namespace Corner.FlatChoice
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 500000
open Physical Nonlinear Folds Reduce Away
variable {N n k j : ℕ} {d : Data N} {B : Base N} {v : Normal}
    {D : Set (E N)} {U Y : Family N} {u w : Field N} {a b c h K θ M : ℝ}

lemma equation (hs : Solves B.d h u) (hr : ClassicalField B.d (U h))
    {z p w : X B} (hz : Reduce.Realizes B (U h) z) (hp : Reduce.Realizes B (residual B.d U h) p)
    (hw : Reduce.Realizes B (Reduce.diff U h u) w) : Acts h z w (-(p+w^2)) := by
  obtain ⟨A⟩ := resolution B hs.1 hr
  have he : A.base = z := ContinuousMap.ext fun x => (A.base_eq x).symm.trans (hz x)
  rw [← he]
  exact (compatible hp (diff_classical hs hr) hw).mp (diff_solves hs)

def small : Regime ℝ := ⟨𝓝[>] 0,id,tendsto_id⟩

lemma spatial (B : Base N) (hr : Reference v B.d D U) (H : Chosen B.d U Y) :
    ∀ n, Spatial small true B.d n (fun i => Y i - U i) := by
  let z := fun i => trace B (U i)
  let p := fun i => trace B (residual B.d U i)
  let w := fun i => trace B (Reduce.diff U i (Y i))
  have hs := Zoom.smoothN hr.1
  have hu : ∀ᶠ i in small.l, Reduce.Realizes B (U (small.h i)) (z i) := hs.mono fun _ hi =>
    trace_eq B hi.2
  have hp : ∀ᶠ i in small.l, Reduce.Realizes B (residual B.d U (small.h i)) (p i) :=
    (Zoom.residual_flat hr.2.1).1.mono fun _ hi => trace_eq B (hi trivial).1
  have hw : ∀ᶠ i in small.l, Reduce.Realizes B (Reduce.diff U i (Y i)) (w i) := by
    filter_upwards [hs,H.1] with i hi he
    exact trace_eq B fun x hx => contDiffAt_const.smul ((he.1 _ hx).sub (hi.2 _ hx))
  have hc : Cost small true w := by
    intro K
    filter_upwards [small.pos,hw,H.2 (K+1)] with i hi hh hb
    apply Cluster.diff_size hi (Real.rpow_nonneg hi.le _) _ hh
    rwa [mul_comm,← Real.rpow_add_one hi.ne']
  have he : ∀ᶠ i in small.l, Acts (small.h i) (z i) (w i) (-(p i+w i^2)) := by
    filter_upwards [hs,H.1,hu,hp,hw] with i hi hh ht hj hk
    exact equation hh.2 hi.1 ht hj hk
  have ht := correction_jets (reference_jets hr.1 hr.2.2.1 hr.2.1 hu)
    (residual_jets small hr.2.1 hp) hc (he.mono fun _ hi => Acts.iff_eq.mp hi)
  intro n
  refine ((ht n).smul (Cost.h small)).spatial ?_ ?_
  · filter_upwards [hs,H.1] with i hi hh x hx
    exact (hh.1 x hx).sub (hi.2 x hx)
  filter_upwards [small.pos,hw] with i hi hh x
  change (Y i - U i) x = i • w i x
  rw [← hh x, Reduce.diff,Pi.smul_apply,smul_inv_smul₀ (show i ≠ 0 from hi.ne')]

theorem Chosen.flat (hd : Geometry d) (hr : Reference v d D U) (H : Chosen d U Y) :
    FlatOn d univ Y U := by
  refine ⟨?_,fun j K _ => ⟨1,one_pos,?_⟩⟩
  · filter_upwards [H.1,Zoom.smoothN hr.1] with h hi hh _ using ⟨hi.1,hh.2⟩
  filter_upwards [((spatial ⟨d,hd⟩ hr H) j).flat K] with h hi _ x hx
  rw [one_mul]
  exact hi _ hx

end Corner.FlatChoice
