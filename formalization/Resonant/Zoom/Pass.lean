module
public import Resonant.Zoom.Limit

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A B P Q : ι → Field N}

variable {U : Ultrafilter ι} {α : Type} {p : Filter α} {I : α → ι} {Y : α → E N}



def limL (U : Ultrafilter ι) (A : ι → Field N) (x : E N) : E N →L[ℝ] ℝ :=
  ∑ i, limF U (diff A (standard i)) x • EuclideanSpace.proj i

lemma components (f : Field N) (x : E N) :
    fderiv ℝ f x = ∑ i, D f (standard i) x • (EuclideanSpace.proj i : E N →L[ℝ] ℝ) := by
  ext v
  have h := congrArg (fderiv ℝ f x) (vector_sum v)
  rw [sum_apply]
  simpa [D,map_sum,mul_comm] using h.symm

lemma BoundedJets.tendL (h : BoundedJets U A) (hi : Tendsto I p U)
    (hy : Tendsto Y p (𝓝 x)) :
    Tendsto (fun t => fderiv ℝ (A (I t)) (Y t)) p (𝓝 (limL U A x)) := by
  simp_rw [components,limL]
  exact tendsto_finsetSum _ fun i _ =>
    ((h.diff (standard i)).tend hi hy).smul_const (EuclideanSpace.proj i : E N →L[ℝ] ℝ)

lemma BoundedJets.deriv (h : BoundedJets U A) (x : E N) :
    HasFDerivAt (limF U A) (limL U A x) x := by
  have hl : Continuous (limL U A) := continuous_finsetSum _
    fun i _ => (h.diff (standard i)).cts.smul continuous_const
  apply hasFDerivAt_of_tendstoUniformlyOnFilter (f := A) (l := U)
    (f' := fun i => fderiv ℝ (A i)) (g' := limL U A)
  · apply Metric.tendstoUniformlyOnFilter_iff.mpr
    intro ε hε
    have ht := ((hl.tendsto x).comp (tendsto_snd (f := (U : Filter ι)))).dist
      (h.tendL tendsto_fst tendsto_snd)
    rw [dist_self] at ht
    exact ht.eventually (Iio_mem_nhds hε)
  · filter_upwards [tendsto_fst.eventually (h.1 (‖x‖+1)),
      tendsto_snd.eventually (continuous_norm.continuousAt.eventually
        (Iio_mem_nhds (show ‖x‖ < ‖x‖+1 by linarith)))] with z hz hy
    exact ((hz _ (le_of_lt hy)).differentiableAt (by simp)).hasFDerivAt
  exact Eventually.of_forall h.bdd.lim

lemma BoundedJets.smooth (h : BoundedJets U A) : ContDiff ℝ ∞ (limF U A) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing A with
  | zero => exact contDiff_zero.mpr h.cts
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (h.deriv x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (limF U A) = limL U A from funext fun x => (h.deriv x).fderiv]
    exact ContDiff.sum fun i _ => (ih (h.diff (standard i))).smul contDiff_const

lemma BoundedJets.direction (h : BoundedJets U A) (v : E N) :
    D (limF U A) v = limF U (Zoom.diff A v) := by
  funext x
  have ht := ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp
    (h.tendL tendsto_id (tendsto_const_nhds (x := x)))
  unfold D
  rw [(h.deriv x).fderiv]
  exact tendsto_nhds_unique ht ((h.diff v).bdd.lim x)

lemma BoundedJets.laplacian (h : BoundedJets U A) (x : E N) :
    Tendsto (fun i => Lap (A i) x) U (𝓝 (Lap (limF U A) x)) := by
  rw [lap_d (h.smooth.contDiffAt.of_le (by simp))]
  refine Tendsto.congr' (f₁ := fun i => ∑ j, D (D (A i) (standard j)) (standard j) x)
    ?_ (tendsto_finsetSum _ fun j _ => ?_)
  · filter_upwards [h.1 ‖x‖] with i hi
    exact (lap_d ((hi x le_rfl).of_le (by simp))).symm
  · rw [h.direction,(h.diff _).direction]
    exact ((h.diff _).diff _).bdd.lim x

end Corner.Zoom

